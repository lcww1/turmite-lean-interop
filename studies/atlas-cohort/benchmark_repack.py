"""Compare whole-frame and two 16-row kernel proofs on the 4,194,304-move control.

Without arguments regenerate the sources and audit repack-benchmark.csv.
Use --run to time the processes. See REPACK.md for interpretation.
"""
import argparse
import csv
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

from benchmark_modules import ENV, HERE, WORD, measure, run
from generate_sparse import snapshot

CLOCK = 4194304
SOURCE = (-104,-104,208,224)
TARGET = (-104,-92,208,208)
COLUMNS = ('round order method rule clock module cells strips stage source_sha256 source_bytes '
           'inputs_sha256 helper_sha256').split()
FIELDS = COLUMNS + ENV + 'utc_start load1_start olean_bytes wall_s rss_bytes load1_end'.split()
HEADER = '''namespace Control
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
set_option Elab.async false
'''
TRAILER = 'end Control\n'


def replay():
    """Unbounded visits, integer directions. Generate both complete sparse snapshots."""
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control rule')
    visits = {}
    x,y,dx,dy = 0,0,0,1
    for _ in range(CLOCK):
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        x,y = x+dx,y+dy
    tape = {z:n%16 for z,n in visits.items() if n%16}
    if (x,y,dx,dy,len(visits),len(tape))!=(68,-48,0,-1,31895,29966):
        raise ValueError('Changed clock or endpoint')
    source = 'import Repack\n'+HEADER
    for name,board,frame in [('src','before',SOURCE),('dst','after',TARGET)]:
        lit = snapshot(frame,4,(x,y,2),tape,True)
        source += f'def {name} : Replay.Frame := ⟨{",".join(map(str,frame))},4⟩\n'
        source += f'def {board} : Snapshot := {lit}\n'
    counts = [sum((i,j) in tape for i in range(-104,104)) for j in range(-92,116)]
    if sum(counts)!=29966:
        raise ValueError('Frame misses support')
    return source+TRAILER,counts


def tree(join,names):
    if len(names)==1:
        return names[0]
    k = len(names)//2
    return f'({join} {tree(join,names[:k])} {tree(join,names[k:])})'


def modules(counts,method):
    if method not in ('A','B','C'):
        raise ValueError('Unknown proof layout')
    texts = {}
    for module,frame in [('Transfer',SOURCE),('Population',TARGET)]:
        repack = module=='Transfer'
        strips = frame[3]//16 if method!='A' else 1
        size = frame[3]//strips
        lines = ['import Inputs',HEADER]
        names = []
        clause = 'equalRows src before dst after' if repack else 'countRows dst after'
        for start in range(0,frame[3],size):
            expected = 'true' if repack else str(sum(counts[start:start+size]))
            name = module.lower()+str(start)
            names.append(name)
            lines.append(f'theorem {name} : Repack.{clause} {start} {size} = {expected} := by decide +kernel')
        proof = tree('Repack.joinEq' if repack else 'Repack.joinCount',names)
        if method=='C':
            # Keep type conversion on the interval bounds when combining proved leaves.
            lines.append('attribute [local irreducible] Repack.equalRows Repack.countRows')
        if repack:
            lines += ['theorem transferCheck : Octa.Repack.check src before dst after = true :=',
                      '  Repack.check (by decide +kernel) '+proof,
                      'theorem same : decode src before = decode dst after :=',
                      '  Octa.Repack.decode_eq transferCheck']
        else:
            lines += ['theorem count : Repack.countRows dst after 0 dst.height = 29966 :=',
                      '  '+proof]
        texts[module] = '\n'.join([*lines,TRAILER])
    return texts


def jobs(inputs,counts,rounds,followup=False):
    common = sha256(inputs.encode()).hexdigest(),sha256((HERE/'Repack.lean').read_bytes()).hexdigest()
    trials = [rounds+1] if followup else range(1,rounds+1)
    for trial in trials:
        methods = 'C' if followup else ('AB' if trial%2 else 'BA')
        for order,method in enumerate(methods,1):
            for name,text in modules(counts,method).items():
                h = SOURCE[3] if name=='Transfer' else TARGET[3]
                for stage in ('check','replay'):
                    yield (trial,order,method,WORD,CLOCK,name,h*208,h//16 if method!='A' else 1,
                           stage,sha256(text.encode()).hexdigest(),len(text.encode()),*common),text


def toolchain():
    os.environ['LEAN_NUM_THREADS'] = '1'
    run(HERE,'lake','build','Repack',stdout=sys.stderr)
    def setting(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    return Path(setting('LEAN_SYSROOT')),setting('LEAN_PATH')


def setup(folder,inputs,root,search):
    env = dict(os.environ,LEAN_PATH=str(folder)+os.pathsep+search,LEAN_SYSROOT=str(root))
    (folder/'Inputs.lean').write_text(inputs)
    subprocess.run([root/'bin/lean','-o','Inputs.olean','Inputs.lean'],cwd=folder,env=env,check=True,stdout=sys.stderr)
    return env


def benchmark_session(base,rounds,followup):
    if sys.platform not in ('darwin','linux'):
        raise ValueError('Peak RSS measurement requires macOS or Linux')
    root,search = toolchain()
    version = run(HERE,root/'bin/lean','--version',stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Unexpected Lean toolchain')
    host = (platform.platform(),os.cpu_count(),version,platform.python_version(),1)
    inputs,counts = replay()
    print('Warm-up and input check',file=sys.stderr,flush=True)
    with TemporaryDirectory(prefix='repack-warm-') as tmp:
        folder = Path(tmp)
        env = setup(folder,inputs,root,search)
        probe = 'import Inputs\n'+HEADER+(
            'theorem warm : Repack.equalRows src before dst after 0 16 = true := by decide +kernel\n'
            f'theorem count : Repack.countRows dst after 0 16 = {sum(counts[:16])} := by decide +kernel\n')
        (folder/'Probe.lean').write_text(probe+TRAILER)
        for task in ('check','replay'):
            print(task,measure(folder,env,root/'bin',task,'Probe'),file=sys.stderr,flush=True)
    writer = csv.writer(sys.stdout,lineterminator='\n')
    if not followup:
        writer.writerow(FIELDS)
    for spec,text in jobs(inputs,counts,rounds,followup):
        trial,_,method,_,_,module,_,_,stage = spec[:9]
        folder = base/f'{trial}{method}'
        if stage=='check':
            if not folder.exists():
                folder.mkdir()
                env = setup(folder,inputs,root,search)
            (folder/(module+'.lean')).write_text(text)
        start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        load = os.getloadavg()[0]
        stats = measure(folder,env,root/'bin',stage,module)
        writer.writerow((*spec,*host,start,f'{load:.3f}',*stats,f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()
        print(trial,method,module,stage,stats,file=sys.stderr,flush=True)


def validate(path):
    """Regenerate the timing inputs and audit paired sessions, including every process."""
    with Path(path).open(newline='') as f:
        reader = csv.DictReader(f,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Changed fields')
        rows = list(reader)
    if len(rows) not in (20,36):
        raise ValueError('Expected two or four paired rounds, then one follow-up')
    rounds = (len(rows)-4)//8
    inputs,counts = replay()
    params = [*jobs(inputs,counts,rounds),*jobs(inputs,counts,rounds,True)]
    host,previous,duration = None,None,None
    values,sizes = {},{}
    for row,(key,text) in zip(rows,params,strict=True):
        if (None in row or not all(row.values()) or
                tuple(row[k] for k in COLUMNS)!=tuple(map(str,key))):
            raise ValueError('Changed order, proof input or measured source')
        trial,_,method,_,_,module,_,_,stage = key[:9]
        machine = tuple(row[k] for k in ENV)
        if ((host and host!=machine) or int(row['cpu_count'])<1 or row['lean_threads']!='1'
                or not row['lean_version'].startswith('Lean (version 4.37.1,')):
            raise ValueError('Changed software or machine')
        start = datetime.fromisoformat(row['utc_start'])
        if start.tzinfo!=timezone.utc or (previous and
                (start<=previous or (start-previous).total_seconds()+0.001<duration)):
            raise ValueError('Inconsistent timing')
        for k in ('source_bytes','olean_bytes','rss_bytes','wall_s','load1_start','load1_end'):
            n = int(row[k]) if k.endswith('_bytes') else float(row[k])
            if not isfinite(n) or n<0 or (not n and not k.startswith('load')):
                raise ValueError('Invalid measurement '+k)
            row[k] = n
        if sizes.setdefault((method,module),row['olean_bytes'])!=row['olean_bytes']:
            raise ValueError('Changed output bytes')
        values[trial,method,module,stage] = row
        host,previous,duration = machine,start,row['wall_s']
    return values


def summary(values):
    """Process wall time and peak RSS, with percentage changes paired within each round."""
    entries = []
    rounds = (len(values)-4)//8
    for module in ('Transfer','Population'):
        for stage in ('check','replay'):
            entry = dict(module=module,stage=stage,rounds=rounds)
            for key,label,unit,scale in [('wall_s','time','s',1),('rss_bytes','rss','mib',2**20)]:
                times = []
                for method in ('A','B'):
                    seq = [values[t,method,module,stage][key]/scale for t in range(1,rounds+1)]
                    entry[method+'_'+unit] = median(seq)
                    times.append(seq)
                entry['C_'+unit] = values[rounds+1,'C',module,stage][key]/scale
                ratios = [100*(b/a-1) for a,b in zip(*times)]
                entry[label+'_pct'] = median(ratios)
                entry[label+'_range'] = min(ratios),max(ratios)
            entries.append(entry)
    return entries


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--run',action='store_true',help='write new raw data to standard output')
    group.add_argument('--input',type=Path,default=HERE/'repack-benchmark.csv',help='CSV to audit')
    parser.add_argument('--rounds',type=int,choices=(2,4),help='paired rounds when timing')
    args = parser.parse_args()
    if args.run:
        with TemporaryDirectory(prefix='repack-') as tmp:
            for followup in (False,True):
                benchmark_session(Path(tmp),args.rounds or 2,followup)
    else:
        if args.rounds:
            parser.error('--rounds requires --run')
        data = validate(args.input)
        print('Validated',len(data),'timed processes.')
        for row in summary(data):
            print(row)
