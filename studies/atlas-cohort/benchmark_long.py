"""Time 16,128 moves on one word with two identical direct controls per round."""
from collections import Counter
from datetime import datetime, timezone
import argparse
import csv
from hashlib import sha256
from itertools import permutations
from math import isfinite
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys

from benchmark_frequent import CUTOFF, ENV, FIELDS, MEASURE, META
from benchmark_interval import expand
from benchmark_sparse import measure, run
from generate_1124 import BITS, BOX, HERE, STEP, STOP, share, snapshot, walk
from generate_frequency import eligible, parts, sources, tree

WORD = 'LLLLLRLLLLRRRLRR'


def modules():
    if (STEP,STOP,BOX,BITS,CUTOFF)!=(256,16384,(-56,-40,96,96),4,16):
        raise ValueError('Changed horizon or geometry')
    path,seeds,hits = eligible(WORD,STOP)
    if Counter(hit[0] for hit in hits.values())!={272:40,464:28}:
        raise ValueError('Unexpected local matches')
    _,saved = walk(WORD,STOP,1,STEP)
    states = {t:snapshot(BOX,BITS,*s,True) for t,s in saved.items()}
    sample = (HERE/'Frontier1124/Long.lean').read_text()
    direct = (HERE/'Frontier1124/Moves02.lean').read_text()
    table = share(states)
    local = [s.replace('(ant band)','rule') for s in sources(WORD,path,seeds)]
    if ('\n'.join(local) not in sample or '\n'.join(table) not in direct or
           'namespace Run'+WORD not in direct or 'import Frontier1124.Moves02\n' not in sample):
        raise ValueError('Unexpected source or checkpoint data')
    plans = [(str(a),','.join(q for _,_,q in parts(a,seeds,hits))) for a in range(STEP,STOP,STEP)]
    if plans!=re.findall(r'^def plan(\d+) : List \(Part rule\) := \[(.*)\]$',sample,re.M):
        raise ValueError('Changed interval plans')
    turns = ','.join('.left' if c=='L' else '.right' for c in WORD)
    header = ['import TurmiteInterop.IntervalReplay','namespace Control',
              'open TurmiteInterop TurmiteInterop.SparseReplay','set_option autoImplicit false',
              'set_option maxRecDepth 65536','set_option maxHeartbeats 64000000',
              'set_option Elab.async false',f'def rule : Word := ⟨[{turns}],by decide⟩',
              'def grid : Replay.Frame := ⟨-56,-40,96,96,4⟩']
    def module(restrict):
        lines = [*header,*(local if restrict else []),*table]
        names = []
        for a,cmd in plans:
            b = int(a)+STEP
            names.append('part'+a)
            lines += [f'theorem part{a} : Segment grid rule at{a} at{b} 256 :=',
                      f'  IntervalReplay.certify (parts := [{cmd}]) (by decide +kernel)'
                      if restrict else '  MovingReplay.certify (by decide +kernel)']
        text = '\n'.join([*lines,'theorem replay : Segment grid rule at256 at16384 16128 :=',
                          '  '+tree(names).replace('Frame.Segment.append','Segment.append'),
                          'end Control',''])
        if expand(text)!=list(states.items()):
            raise ValueError('Changed decoded checkpoints')
        return text
    control = module(False)
    return dict(A=control,B=control,R=module(True))


def jobs():
    texts = modules()
    for trial,seq in enumerate(sorted(permutations('ABR'),key=lambda p:
            sha256(('long1124-v1/'+''.join(p)).encode()).digest()),1):
        for position,name in enumerate(seq,1):
            text = texts[name]
            data = text.encode()
            yield (trial,position,WORD,1112,name,STEP,STOP,STOP-STEP,63,
                   2 if name=='R' else 0,68 if name=='R' else 0,sha256(data).hexdigest(),len(data)),text


def benchmark():
    os.environ['LEAN_NUM_THREADS']='2'
    run(HERE,'lake','build','TurmiteInterop.IntervalReplay',stdout=sys.stderr)
    def setting(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    path,tools = setting('LEAN_PATH'),Path(setting('LEAN_SYSROOT'))/'bin'
    version = run(HERE,tools/'lean','--version',stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Use pinned Lean')
    host = (platform.platform(),os.cpu_count(),version,platform.python_version(),2)
    work = list(jobs())
    for name in ('A','R'):
        print('Warm-up',name,file=sys.stderr,flush=True)
        measure(tools,path,next(text for spec,text in work if spec[4]==name))
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,text in work:
        print('Timing',*spec[:5],file=sys.stderr,flush=True)
        start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        before = os.getloadavg()[0]
        stats = measure(tools,path,text)
        writer.writerow((*spec,*host,start,f'{before:.3f}',*stats,f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()


def report(file):
    with file.open(newline='') as src:
        reader = csv.DictReader(src,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Changed timing columns')
        rows = list(reader)
    sizes,values,loads,host,last = {},{},[],None,None
    for row,(spec,_) in zip(rows,jobs(),strict=True):
        if None in row or not all(row.values()) or tuple(row[k] for k in META)!=tuple(map(str,spec)):
            raise ValueError('Changed schedule or generated source')
        machine = tuple(row[k] for k in ENV)
        t = datetime.fromisoformat(row['utc_start'])
        if (host and host!=machine or t.tzinfo!=timezone.utc or last and t<=last or
                row['lean_threads']!='2' or not row['lean_version'].startswith('Lean (version 4.37.1,') or
                int(row['cpu_count'])<1):
            raise ValueError('Changed host or unordered timestamps')
        host,last = machine,t
        trial,name = spec[0],spec[4]
        values[trial,name] = item = {}
        for k in (*MEASURE,'load1_start','load1_end'):
            n = int(row[k]) if k.endswith('_bytes') else float(row[k])
            if not isfinite(n) or n<0 or (not n and not k.startswith('load')):
                raise ValueError('Invalid measurement '+k)
            item[k] = n
        loads.extend([item['load1_start'],item['load1_end']])
        size = spec[-1],item['olean_bytes']
        if sizes.setdefault('R' if name=='R' else 'direct',size)!=size:
            raise ValueError('Changed size for identical module')
    print('Source and compiled bytes',sizes,'load',min(loads),median(loads),max(loads))
    for k in ('check_s','replay_s'):
        ratios,spread = [],[]
        for trial in range(1,7):
            a,b,r = [values[trial,m][k] for m in 'ABR']
            d = (a+b)/2
            ratios.append(r/d)
            spread.append(abs(a-b)/d)
            print(k,trial,a,b,r,f'{r/d:.4f}',f'{abs(a-b)/d:.4f}')
        print(k,'median restricted/direct',median(ratios),'median control gap',median(spread),
              'restricted faster',sum(x<1 for x in ratios))


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--input',type=Path,default=HERE/'long-benchmark.csv')
    group.add_argument('--run',action='store_true')
    args = cli.parse_args()
    if args.run:
        benchmark()
    else:
        report(args.input)
