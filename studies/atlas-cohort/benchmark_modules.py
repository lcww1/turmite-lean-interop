"""Measure local and cross-module sharing in consecutive verified proof blocks.

Run without options to regenerate the inputs and audit the saved CSV. Use
--run on macOS or Linux to collect new data and --input to audit another CSV.
See MODULES.md for the protocol and verify_modules.py for proof equivalence.
"""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys
import tempfile
import time

from benchmark_spacing import ENV, BITS, HERE, WORD, append, run, snapshot
from generate_mega import MEGA
from generate_sparse import SETTINGS

START, END, STEP, BLOCK = 524288, 557056, 512, 8192
BOX = MEGA.initial
PARTS = tuple(range(4))
SEAMS = range(START+BLOCK,END,BLOCK)
NAMES = ('Basis',*(f'Part{i}' for i in PARTS),'Joined')
DESIGN = ('ABDC','BCAD','CDBA','DACB')
META = 'round order rule method start end spacing block stage module rep source_sha256 source_bytes'.split()
FIELDS = META + ENV + 'utc_start load1_start olean_bytes wall_s rss_bytes load1_end'.split()


def checkpoints():
    """Rotate a unit vector and count departures from blank without modular reduction."""
    if (WORD,BITS,BOX,MEGA.start,MEGA.step)!=('LLRRRRLRRLRLRLRR',4,(-56,-56,112,128),START,STEP):
        raise ValueError('Unexpected control settings')
    x,y,dx,dy = 0,0,0,1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,states = {},{}
    for t in range(END+1):
        if t>=START and t%STEP==0:
            tape = {z:n%len(WORD) for z,n in visits.items() if n%len(WORD)}
            states[t] = snapshot(BOX,BITS,(x,y,sides[dx,dy]),tape,True)
        if t==END:
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%len(WORD)]=='L' else (dy,-dx)
        visits[x,y] = n+1
        x,y = x+dx,y+dy
    if (x,y,dx,dy)!=(22,12,0,-1) or len(states)!=65:
        raise ValueError('Unexpected endpoint')
    return states


def place(i):
    return range(START+i*BLOCK,START+(i+1)*BLOCK+1,STEP)


def state_name(method,i,t):
    return ('Control.' if method=='D' and t in SEAMS else f'Control.P{i}.')+f'at{t}'


def modules(states,method):
    """A/B name repeated nonzero tiles locally, C shares tiles, D adds shared seams."""
    pattern = re.compile(r'0x[0-9a-f]+')
    def counts(times):
        return Counter(v for t in times for v in pattern.findall(states[t]) if v!='0x0')
    uses = [counts(place(i)) for i in PARTS]
    owners = Counter(v for group in uses for v in group)
    common = {v:f's{j}' for j,v in enumerate(owners) if owners[v]>1 and method in 'CD'}
    def emit(times,labels):
        names = common | labels
        raw = {label:v for v,label in names.items()}
        lines = [f'def {k} : Nat := {v}' for v,k in labels.items()]
        for t in times:
            body = pattern.sub(lambda m:names.get(m[0],m[0]),states[t])
            if re.sub(r'\b[su]\d+\b',lambda m:raw[m[0]],body)!=states[t]:
                raise ValueError('Changed checkpoint')
            lines.append(f'def at{t} : Snapshot := {body}')
        return lines
    def source(imports,ns,lines):
        return '\n'.join([*('import '+m for m in imports),'namespace '+ns,
                         'open TurmiteInterop TurmiteInterop.SparseReplay',SETTINGS,
                         *lines,'end '+ns,''])
    turns = ','.join('.left' if c=='L' else '.right' for c in WORD)
    seams = SEAMS if method=='D' else ()
    texts = {'Basis':source(['TurmiteInterop.MovingReplay'],'Control',[
        f'def rule : Word := ⟨[{turns}],by decide⟩',
        f'def grid : Replay.Frame := ⟨{",".join(map(str,BOX))},{BITS}⟩',
        *emit(seams,common)])}
    for i in PARTS:
        local = {v:f'u{j}' for j,(v,k) in enumerate(uses[i].items()) if k>1 and v not in common}
        lines = emit((t for t in place(i) if t not in seams),local)
        parts = []
        for t in place(i)[1:]:
            parts.append(f'step{t}')
            lines += [f'theorem step{t} : Segment grid rule at{t-STEP} at{t} {STEP} :=',
                      '  MovingReplay.certify (by decide +kernel)']
        lines += [f'theorem replay : Segment grid rule at{place(i)[0]} at{place(i)[-1]} {BLOCK} :=',
                  '  '+append(parts)]
        texts[f'Part{i}'] = source(['Basis'],f'Control.P{i}',lines)
    texts['Joined'] = source(NAMES[1:-1],'Control',[
        f'theorem replay : Segment grid rule P0.at{START} P3.at{END} {END-START} :=',
        '  '+append([f'P{i}.replay' for i in PARTS])])
    return texts


def inventory(states):
    """Count nonzero slots by time and distinct tile values by importing block."""
    slots = {t:[v for v in re.findall(r'0x[0-9a-f]+',s) if v!='0x0']
             for t,s in states.items()}
    users = Counter(v for i in PARTS for v in {v for t in place(i) for v in slots[t]})
    return sum(map(len,slots.values())),users


def jobs():
    states = checkpoints()
    texts = {m:modules(states,m) for m in 'ABCD'}
    if (texts['A']!=texts['B'] or any(set(col)!=set(texts) for col in zip(*DESIGN))
            or Counter((a,b) for row in DESIGN for a,b in zip(row,row[1:]))!=
            Counter((a,b) for a in texts for b in texts if a!=b)):
        raise ValueError('Different controls or unbalanced design')
    _,users = inventory(states)
    for m,group in texts.items():
        occurrences = Counter(v for s in group.values()
                              for v in re.findall(r'0x[0-9a-f]+',s) if v!='0x0')
        if (tuple(group)!=NAMES or occurrences!=(users if m in 'AB' else Counter(users.keys()))
                or sum(s.count(': Snapshot :=') for s in group.values())!=(65 if m=='D' else 68)):
            raise ValueError('Incorrect sharing')
    for trial,order in enumerate(DESIGN,1):
        for pos,m in enumerate(order,1):
            yield (trial,pos,WORD,m,START,END,STEP,BLOCK),texts[m]


def stages(texts):
    for task in ('check','replay','import'):
        for rep in range(1,4 if task=='import' else 2):
            for name in (('Part0','Joined') if task=='import' else NAMES):
                data = texts[name].encode()
                yield task,name,rep,sha256(data).hexdigest(),len(data)


def toolchain():
    os.environ['LEAN_NUM_THREADS'] = '2'
    run(HERE,'lake','build','TurmiteInterop.MovingReplay',stdout=sys.stderr)
    def setting(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    return Path(setting('LEAN_SYSROOT')),setting('LEAN_PATH')


def setup(folder,texts,root,search):
    for name,source in texts.items():
        (folder/(name+'.lean')).write_bytes(source.encode())
    for name in ('Part0','Joined'):
        (folder/('Read'+name+'.lean')).write_text('import '+name+'\n')
    return dict(os.environ,LEAN_PATH=str(folder)+os.pathsep+search,LEAN_SYSROOT=str(root))


def measure(folder,env,tools,task,name):
    args = {'check':[tools/'lean','-o',name+'.olean',name+'.lean'],
            'replay':[tools/'leanchecker','--verbose',name],
            'import':[tools/'lean','Read'+name+'.lean']}[task]
    with tempfile.TemporaryFile() as log:
        start = time.perf_counter()
        with subprocess.Popen(args,cwd=folder,env=env,stdout=log,stderr=subprocess.STDOUT) as child:
            _,status,usage = os.wait4(child.pid,0)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter()-start
        log.seek(0)
        output = log.read().decode().strip()
    if child.returncode or output!=('replaying '+name if task=='replay' else ''):
        raise RuntimeError(f'{args} exited {child.returncode} {output[:500]}')
    rss = usage.ru_maxrss * (1 if sys.platform=='darwin' else 1024)
    return (folder/(name+'.olean')).stat().st_size,f'{elapsed:.6f}',rss


def benchmark():
    if sys.platform not in ('darwin','linux'):
        raise ValueError('Peak RSS measurement requires macOS or Linux')
    root,search = toolchain()
    version = run(HERE,root/'bin/lean','--version',stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Use pinned Lean')
    host = (platform.platform(),os.cpu_count(),version,platform.python_version(),2)
    work = list(jobs())
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    for k,(spec,texts) in enumerate([work[0],*work]):
        print('Warm-up' if k==0 else 'Timing',*spec[:4],file=sys.stderr,flush=True)
        with tempfile.TemporaryDirectory(prefix='turmite-') as tmp:
            folder = Path(tmp)
            env = setup(folder,texts,root,search)
            for stage in stages(texts):
                start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
                load = os.getloadavg()[0]
                stats = measure(folder,env,root/'bin',*stage[:2])
                if k:
                    writer.writerow((*spec,*stage,*host,start,f'{load:.3f}',*stats,
                                     f'{os.getloadavg()[0]:.3f}'))
                    sys.stdout.flush()


METRICS = ('source_bytes','olean_bytes','basis_source_bytes','basis_olean_bytes',
           'part_source_bytes','part_olean_bytes','check_s','replay_s','part_s','import_s',
           'check_rss_bytes','replay_rss_bytes','part_rss_bytes','import_rss_bytes')


def summarize(processes):
    """Count each source and olean once. Sum serial times and take maximum RSS."""
    results = {}
    for size in ('source_bytes','olean_bytes'):
        sizes = [row[size] for row in processes if row['stage']=='check']
        results[size] = sum(sizes)
        results['basis_'+size] = sizes[0]
        results['part_'+size] = sum(sizes[:2])
    for key in ('check','replay','part','import'):
        probe = key in ('part','import')
        if probe:
            name = 'Part0' if key=='part' else 'Joined'
            group = [r for r in processes if r['stage']=='import' and r['module']==name]
        else:
            group = [r for r in processes if r['stage']==key]
        results[key+'_s'] = (median if probe else sum)(r['wall_s'] for r in group)
        results[key+'_rss_bytes'] = (median if probe else max)(r['rss_bytes'] for r in group)
    results['loads'] = [r[k] for r in processes for k in ('load1_start','load1_end')]
    return results


def validate(path):
    """Audit every process, regenerate the timed modules and enforce the schedule."""
    with path.open(newline='') as stream:
        reader = csv.DictReader(stream,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Changed columns')
        rows = list(reader)
    if len(rows)!=288:
        raise ValueError('Expected 288 measured processes')
    values,sizes,host,prior,elapsed = {},{},None,None,None
    records = iter(rows)
    for spec,texts in jobs():
        group = []
        for stage in stages(texts):
            row = next(records)
            if None in row or not all(row.values()) or (
                    tuple(row[k] for k in META)!=tuple(map(str,(*spec,*stage)))):
                raise ValueError('Changed schedule or generated source')
            machine = tuple(row[k] for k in ENV)
            if (host and host!=machine or int(row['cpu_count'])<1 or row['lean_threads']!='2'
                    or not row['lean_version'].startswith('Lean (version 4.37.1,')):
                raise ValueError('Inconsistent host settings')
            start = datetime.fromisoformat(row['utc_start'])
            if start.tzinfo!=timezone.utc or (prior and (
                    start<=prior or (start-prior).total_seconds()+0.001<elapsed)):
                raise ValueError('Inconsistent time order')
            for k in ('source_bytes','olean_bytes','wall_s','rss_bytes','load1_start','load1_end'):
                n = int(row[k]) if k.endswith('_bytes') else float(row[k])
                if not isfinite(n) or n<0 or (not n and not k.startswith('load')):
                    raise ValueError('Invalid measurement '+k)
                row[k] = n
            host,prior,elapsed = machine,start,row['wall_s']
            key = ('A' if spec[3]=='B' else spec[3],stage[1])
            if sizes.setdefault(key,row['olean_bytes'])!=row['olean_bytes']:
                raise ValueError('Changed olean size')
            group.append(row)
        values[spec[0],spec[3]] = summarize(group)
    return values


def paired(values,key):
    """Group by round. Return measurements, paired ratios and absolute control gaps."""
    samples,ratios,gaps = [],[],[]
    for trial in range(1,5):
        a,b,c,d = (values[trial,m][key] for m in 'ABCD')
        ref = (a+b)/2
        samples.append((ref,c,d))
        ratios.append((1,c/ref,d/ref))
        gaps.append(abs(a-b)/ref)
    return samples,ratios,gaps


def report(values):
    slots,users = inventory(checkpoints())
    print('Nonzero slots, local literals, distinct literals',slots,sum(users.values()),len(users))
    print('Number of blocks using a literal, frequency',sorted(Counter(users.values()).items()))
    loads = [n for r in values.values() for n in r['loads']]
    print('One-minute load (min, median, max)',min(loads),median(loads),max(loads))
    print('metric method median median_change_pct min_change_pct max_change_pct lower_of_four')
    for key in METRICS:
        samples,ratios,gaps = paired(values,key)
        if not key.endswith('_bytes') or 'rss' in key:
            print('Control gap %',key,*(round(100*f(gaps),2) for f in (min,median,max)))
        for name,vs,rs in zip(('AB','C','D'),zip(*samples),zip(*ratios),strict=True):
            print(key,name,round(median(vs),8),*(round(100*(f(rs)-1),2)
                  for f in (median,min,max)),sum(r<1 for r in rs))


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--input',type=Path,default=HERE/'modules-benchmark.csv')
    group.add_argument('--run',action='store_true')
    args = cli.parse_args()
    if args.run:
        benchmark()
    else:
        report(validate(args.input))
