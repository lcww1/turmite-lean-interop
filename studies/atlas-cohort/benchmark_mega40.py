"""Compare spacings on every refined 1,024-move interval, including the snapshot costs.

Run the benchmark via lake env after building Mega40.Shared. With no flag,
regenerate each timed Lean input and check the stored ledger. See MEGA40.md.
"""
import argparse
from bisect import bisect_left
from collections import Counter
import csv
from datetime import datetime, timezone
from math import isfinite
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

from benchmark_exit_spacing import batch
from benchmark_frequent import ENV
from benchmark_long_spacing import digest
import generate_mega40
from generate_mega40 import MEGA40
from generate_quad import HERE, WORD, append

META = ('round order start end chosen spacing block source_bytes '
        'shared_sha256 block_sha256 trial_sha256').split()
METRICS = ('compile_s compile_cpu_s compile_peak_bytes replay_s replay_cpu_s '
           'replay_peak_bytes olean_bytes').split()
FIELDS = META + ENV + ['utc_start','load1_start'] + METRICS + ['load1_end']
INPUTS = HERE/'Mega40'
ROWS = HERE/'mega40-spacing.csv'


def trial(source,t,step,plan=MEGA40):
    """Retain only the snapshots and local tiles used by this interval."""
    m = plan
    grid = 'grid'+str(bisect_left(m.exits,t+1)) if t<m.exits[-1] else 'grid'
    times = list(range(t,t+1025,step))
    if (times[-1]!=t+1024 or any(i not in m.times for i in times)
            or m.frame_at(t+1)!=m.frame_at(t+1024)):
        raise ValueError('Unexpected clock or frame')
    states = {int(i):s for i,s in re.findall(r'^def at(\d+) : Snapshot := (.+)$',source,re.M)
              if int(i) in times}
    if set(states)!=(set(times)-set(m.ends)):
        raise ValueError('Missing state')
    local = dict(re.findall(r'^def (tile\d+At\d+) : Nat := (.+)$',source,re.M))
    token = r'tile\d+At\d+'
    uses = Counter(re.findall(token,'\n'.join(states.values())))
    names = {k:v for k,v in local.items() if uses[k]>1}
    inline = {k:v for k,v in local.items() if uses[k]==1}
    lines = [f'import {m.name}.Shared','namespace Control',
             'open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay',
             f'open TurmiteLean.Highways.Frontier.{WORD} (band)',f'open {m.ns}',
             'set_option autoImplicit false','set_option maxRecDepth 65536',
             'set_option maxHeartbeats 32000000','set_option Elab.async false']
    lines += [f'def {k} : Nat := {v}' for k,v in names.items()]
    for i,expr in states.items():
        body = re.sub(token,lambda k:inline.get(k[0],k[0]),expr)
        if (re.sub(token,lambda k:names.get(k[0],k[0]),body)!=
                re.sub(token,lambda k:local.get(k[0],k[0]),expr)):
            raise ValueError('Changed tile expression')
        lines.append(f'def at{i} : Snapshot := {body}')
    for i in times[1:]:
        lines += [f'theorem part{i} : Segment {grid} (ant band) at{i-step} at{i} {step} :=',
                  '  MovingReplay.certify (by decide +kernel)']
    lines += [f'theorem complete : Segment {grid} (ant band) at{t} at{t+1024} 1024 :=',
              '  '+append([f'part{i}' for i in times[1:]]),'end Control','']
    return '\n'.join(lines)


def jobs(plan=MEGA40):
    """Counterbalance within each interval, repeating in exact reverse order."""
    m = plan
    expected = {'Mega40': (25,15), 'Mega48': (25,6)}
    if (len(m.split),len(m.quarter))!=expected.get(m.name) or m.step!=1024:
        raise ValueError('Unexpected adaptive policy')
    inputs = INPUTS if m.name=='Mega40' else HERE/m.name
    shared = digest((inputs/'Shared.lean').read_bytes())
    cases = sorted(m.split+m.quarter,key=lambda t:digest(f'{m.name.lower()}-{t}'.encode()))
    by_kind = Counter()
    queue = []
    for t in cases:
        block = m.ends[bisect_left(m.ends,t+1024)]
        source = (inputs/f'Block{block}.lean').read_bytes()
        chosen = 256 if t in m.quarter else 512
        steps = [256,512,1024] if chosen==256 else [512,1024]
        k = by_kind[chosen]%len(steps)
        by_kind[chosen]+=1
        for step in steps[k:]+steps[:k]:
            text = trial(source.decode(),t,step,m)
            queue.append(((t,t+1024,chosen,step,block,len(text.encode()),
                          shared,digest(source),digest(text.encode())),text))
    for r,group in [(1,queue),(2,queue[::-1])]:
        for i,(spec,text) in enumerate(group,1):
            yield (r,i,*spec),text


def measure(tools,text):
    with TemporaryDirectory(prefix='mega40-') as tmp:
        folder = Path(tmp)
        (folder/'Control.lean').write_bytes(text.encode())
        env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH'],
                   LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(tools.parent))
        build = batch(folder,env,[[tools/'lean','-o','Control.olean','Control.lean']])
        replay = batch(folder,env,[[tools/'leanchecker','--verbose','Control']],['Control'])
        return (*build[:3],*replay[:3],(folder/'Control.olean').stat().st_size)


def benchmark(plan=MEGA40):
    if sys.platform not in ('darwin','linux') or 'LEAN_PATH' not in os.environ:
        raise RuntimeError('Use lake env on macOS or Linux')
    tools = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
    version = subprocess.check_output([tools/'lean','--version'],text=True).strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Use the pinned Lean release')
    host = (platform.platform(),os.cpu_count(),version,platform.python_version(),1)
    work = list(jobs(plan))
    for step in (1024,512,256):
        print('Warm-up',step,file=sys.stderr,flush=True)
        measure(tools,next(text for spec,text in work if spec[5]==step))
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,text in work:
        print('Timing',*spec[:6],file=sys.stderr,flush=True)
        start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        load = os.getloadavg()[0]
        metrics = measure(tools,text)
        writer.writerow((*spec,*host,start,f'{load:.3f}',*metrics,f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()


def validate(path,plan=MEGA40):
    """Check schedule, Lean inputs, metric consistency and host identity."""
    with path.open(newline='') as src:
        reader = csv.DictReader(src,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Changed columns')
        rows = list(reader)
    if len(rows)!=2*(2*len(plan.split)+3*len(plan.quarter)):
        raise ValueError('Incomplete ledger')
    host,previous,duration = None,None,None
    sizes,values = {},{}
    for (spec,_),row in zip(jobs(plan),rows,strict=True):
        if None in row or not all(row.values()) or tuple(row[k] for k in META)!=tuple(map(str,spec)):
            raise ValueError('Changed schedule, input block or generated Lean text')
        machine = tuple(row[k] for k in ENV)
        timestamp = datetime.fromisoformat(row['utc_start'])
        if (host and host!=machine or row['lean_threads']!='1' or int(row['cpu_count'])<1
                or not row['lean_version'].startswith('Lean (version 4.37.1,')
                or timestamp.tzinfo!=timezone.utc):
            raise ValueError('Unexpected environment')
        if previous and (timestamp-previous).total_seconds()+0.01<duration:
            raise ValueError('Overlapping records')
        m = {k:(int(row[k]) if k.endswith('_bytes') else float(row[k])) for k in
             ['source_bytes',*METRICS,'load1_start','load1_end']}
        if any(not isfinite(v) or v<0 or (not k.startswith('load') and v==0)
               for k,v in m.items()):
            raise ValueError('Invalid measurement')
        if sizes.setdefault(spec[-1],m['olean_bytes'])!=m['olean_bytes']:
            raise ValueError('Compiled size changed on identical input')
        host,previous = machine,timestamp
        duration = m['elapsed_s'] = m['compile_s']+m['replay_s']
        m['peak_bytes'] = max(m['compile_peak_bytes'],m['replay_peak_bytes'])
        values[spec[0],spec[2],spec[5]] = m
    return values


def report(values,plan=MEGA40):
    loads = [v[k] for v in values.values() for k in ('load1_start','load1_end')]
    print('One-minute load minimum/median/maximum',min(loads),median(loads),max(loads))
    for cases,step in [(plan.split,512),(plan.quarter,512),(plan.quarter,256)]:
        print(len(cases),'intervals in two rounds;',step,'compared with 1024')
        print('metric                     baseline  candidate    paired median  smaller')
        for k in next(iter(values.values())):
            if k.startswith('load'):
                continue
            scale = 2**20 if k.endswith('_bytes') else 1
            a,b = [[values[r,t,s][k]/scale for r in (1,2) for t in cases] for s in (1024,step)]
            ratios = [100*(y/x-1) for x,y in zip(a,b)]
            print(f'{k.replace("_bytes","_MiB"):25} {median(a):9.3f} {median(b):9.3f}'
                  f' {median(ratios):+12.2f}% {sum(x<0 for x in ratios):5}/{len(ratios)}')


def sizes(baseline=MEGA40,source=generate_mega40,compact=None):
    """Exact source byte counts for three schedules. Only the adaptive schedule is built in full."""
    from dataclasses import replace
    from generate_mega8 import Checkpoints
    from generate_octa import proposals

    origin = source.checkpoints().origin
    print('policy,intervals,shared_bytes,block_bytes,other_bytes,total_bytes')
    for name,plan in [('adaptive',baseline),
                      *[(str(n),replace(baseline,step=n,split=(),quarter=())) for n in (512,1024)]]:
        sizes = Counter()
        stream = proposals(plan,Checkpoints(origin,plan),pack=source.pack,literal=source.literal)
        for path,text in stream:
            # Mega40 stores an identity repack. Other schedules may shift tiles.
            if path.name=='Compact.lean':
                text = path.read_text() if compact is None else compact(text,plan)
            if plan==baseline and text.encode()!=path.read_bytes():
                raise ValueError('Unexpected production source '+str(path))
            key = 'blocks' if path.stem.startswith('Block') else ('shared' if path.stem=='Shared' else 'other')
            sizes[key]+=len(text.encode())
        print(name,len(plan.times)-1,sizes['shared'],sizes['blocks'],sizes['other'],
              sum(sizes.values()),sep=',',flush=True)


def main(plan=MEGA40,source=generate_mega40,compact=None,rows=ROWS,description=__doc__):
    parser = argparse.ArgumentParser(description=description)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--run',action='store_true',help='time new proofs, using lake env')
    modes.add_argument('--sizes',action='store_true',help='regenerate full schedule sizes')
    modes.add_argument('--csv',type=Path,default=rows)
    args = parser.parse_args()
    if args.run:
        benchmark(plan)
    elif args.sizes:
        sizes(plan,source,compact)
    else:
        report(validate(args.csv,plan),plan)


if __name__=='__main__':
    main()
