"""Compare 256, 512 and 1,024 moves per checkpoint across three blank walks.

Run with --run on macOS or Linux for new measurements, or without options
to rebuild the timed texts, audit the recorded CSV and reproduce the report.
"""
from collections import Counter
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

from benchmark_spacing import ENV, FIELDS, MEASURE, META, append, expand, measure, run, share, snapshot
from generate_1296 import HERE, BITS, BOX, STEP, STRIDE, selected
from generate_726 import trace

MOVES = 16384
STRIDES = dict(A=256, B=256, C=512, D=1024)
TARGETS = {
    'LLLLLLLLLRLLLLRR': (1, 509, 8, 1066),
    'LRLRLRLRRLRL': (14, 1496, 9, 1105),
    'LRLRLRLRRLRRRRRL': (29, 2309, 20, 1033),
}


def screen():
    """Select the minimum, median and maximum by distinct departure sites."""
    rows = selected()
    if (len(rows), BITS, BOX, STEP, STRIDE) != (31, 4, (-56,-56,128,112), 256, 1024):
        raise ValueError('Changed cohort or frame')
    ranks = []
    for i,row in enumerate(rows,1):
        word = row['rule']
        points = [(x,y) for x,y,_,_ in trace(word,MOVES)]
        tiles = [((x-BOX[0])//16,(y-BOX[1])//16) for x,y in points]
        ranks.append((len(set(points)),word,i,len(set(tiles)),
                      sum(a!=b for a,b in zip(tiles,tiles[1:]))))
    ranks.sort()
    if len({r[0] for r in ranks})!=31:
        raise ValueError('Tied ranks')
    targets = {w:(i,n,k,c) for n,w,i,k,c in ranks[::15]}
    if targets!=TARGETS:
        raise ValueError('Unexpected rules or departure counts')
    return targets


def checkpoints(word,i,sites):
    """Rotate a vector, track integer visit counts, reduce only when saving."""
    x,y,dx,dy = 0,0,0,1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,states = {},{}
    for t in range(MOVES+1):
        if t%STEP==0:
            tape = {z:n%len(word) for z,n in visits.items() if n%len(word)}
            states[t] = snapshot(BOX,BITS,(x,y,sides[dx,dy]),tape,True)
        if t==MOVES:
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if word[n%len(word)]=='L' else (dy,-dx)
        visits[x,y] = n+1
        x,y = x+dx,y+dy
    raw = (HERE/'Frontier1296'/f'Moves{i:02d}.lean').read_text()
    common = [(t,v) for t,v in expand(raw) if t<=MOVES]
    if (len(visits)!=sites or 'namespace Run'+word+'\n' not in raw or
            common!=[(t,states[t]) for t in (STEP,*range(STRIDE,MOVES+1,STRIDE))]):
        raise ValueError('Mismatch against checked prefix '+word)
    return states


def module(word,states,spacing):
    literals = {t:states[t] for t in range(0,MOVES+1,spacing)}
    turns = ','.join('.left' if c=='L' else '.right' for c in word)
    lines = ['import TurmiteInterop.MovingReplay','namespace Control',
             'open TurmiteInterop TurmiteInterop.SparseReplay','set_option autoImplicit false',
             'set_option maxRecDepth 65536','set_option maxHeartbeats 32000000',
             'set_option Elab.async false',f'def rule : Word := ⟨[{turns}],by decide⟩',
             f'def grid : Replay.Frame := ⟨{",".join(map(str,BOX))},{BITS}⟩',*share(literals)]
    names = []
    for a in range(0,MOVES,spacing):
        b = a+spacing
        names.append(f'part{b}')
        lines += [f'theorem part{b} : Segment grid rule at{a} at{b} {spacing} :=',
                  '  MovingReplay.certify (by decide +kernel)']
    lines += [f'theorem replay : Segment grid rule at0 at{MOVES} {MOVES} :=',
              '  '+append(names),'end Control','']
    text = '\n'.join(lines)
    if expand(text)!=list(literals.items()):
        raise ValueError('Changed checkpoint after sharing')
    return text


def jobs():
    """Four Williams rows per word, with a different row per word in each round."""
    design = ['ABDC','BCAD','CDBA','DACB']
    if (any(set(col)!=set(STRIDES) for col in zip(*design)) or
            Counter((a,b) for r in design for a,b in zip(r,r[1:]))!=
            Counter((a,b) for a in STRIDES for b in STRIDES if a!=b)):
        raise ValueError('Unbalanced design')
    texts = {}
    targets = list(screen().items())
    for word,(i,sites,*_) in targets:
        states = checkpoints(word,i,sites)
        for step in sorted(set(STRIDES.values())):
            texts[word,step] = module(word,states,step)
    for trial in range(4):
        for slot in range(3):
            rank = (slot+trial)%3
            word = targets[rank][0]
            for pos,name in enumerate(design[(trial+rank)%4],1):
                step = STRIDES[name]
                text = texts[word,step]
                data = text.encode()
                yield (trial+1,slot*4+pos,word,name,0,MOVES,MOVES,step,MOVES//step,
                       MOVES//step+1,sha256(data).hexdigest(),len(data)),text


def benchmark():
    os.environ['LEAN_NUM_THREADS']='2'
    run(HERE,'lake','build','TurmiteInterop.MovingReplay',stdout=sys.stderr)
    def setting(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    path,tools = setting('LEAN_PATH'),Path(setting('LEAN_SYSROOT'))/'bin'
    version = run(HERE,tools/'lean','--version',stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Use pinned Lean')
    host = (platform.platform(),os.cpu_count(),version,platform.python_version(),2)
    work = list(jobs())
    for name in ('D','A'):
        print('Warm-up',name,file=sys.stderr,flush=True)
        measure(tools,path,next(text for spec,text in work if spec[3]==name))
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,text in work:
        print('Timing',*spec[:4],file=sys.stderr,flush=True)
        start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        before = os.getloadavg()[0]
        stats = measure(tools,path,text)
        writer.writerow((*spec,*host,start,f'{before:.3f}',*stats,f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()


def validate(file):
    """Rebuild the job list and reject changes in row order, sources or host."""
    with file.open(newline='') as src:
        reader = csv.DictReader(src,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Changed timing columns')
        rows = list(reader)
    if len(rows)!=48:
        raise ValueError('Incomplete trial set')
    sizes,values,host,last = {},{},None,None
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
        trial,word,name,spacing = spec[0],spec[2],spec[3],spec[7]
        values[word,trial,name] = item = {}
        for k in ('source_bytes',*MEASURE,'load1_start','load1_end'):
            n = int(row[k]) if k.endswith('_bytes') else float(row[k])
            if not isfinite(n) or n<0 or (not n and not k.startswith('load')):
                raise ValueError('Invalid measurement '+k)
            item[k] = n
        if sizes.setdefault((word,spacing),item['olean_bytes'])!=item['olean_bytes']:
            raise ValueError('Changed compiled size for identical source')
    return values


def paired(values,word,key):
    """Values, ratios to the two-control mean, relative difference of controls."""
    samples,ratios,gaps = [],[],[]
    for trial in range(1,5):
        a,b,c,d = (values[word,trial,name][key] for name in 'ABCD')
        ref = (a+b)/2
        samples.append((ref,c,d))
        ratios.append((1,c/ref,d/ref))
        gaps.append(abs(a-b)/ref)
    return samples,ratios,gaps


def report(values):
    loads = [r[k] for r in values.values() for k in ('load1_start','load1_end')]
    print('One-minute load (min, median, max)',min(loads),median(loads),max(loads))
    for word,(i,n,k,c) in TARGETS.items():
        print(word,'Moves%02d'%i,'sites',n,'tiles',k,'crossings',c)
        print('spacing metric median median_change_pct min_change_pct max_change_pct lower_of_four')
        for key in ('source_bytes',*MEASURE):
            samples,ratios,gaps = paired(values,word,key)
            if key.endswith('_s'):
                print('Control gap %',key,*(round(100*f(gaps),2) for f in (min,median,max)))
            for step,vs,rs in zip((256,512,1024),zip(*samples),zip(*ratios),strict=True):
                print(step,key,median(vs),*(round(100*(f(rs)-1),2) for f in (median,min,max)),
                      sum(r<1 for r in rs))

    print('All 12 (rule, round) pairs: spacing metric median_change_pct lower_of_twelve')
    for key in ('source_bytes',*MEASURE):
        ratios = [r for word in TARGETS for r in paired(values,word,key)[1]]
        for step,rs in zip((256,512,1024),zip(*ratios),strict=True):
            if step!=256:
                print(step,key,round(100*(median(rs)-1),2),sum(r<1 for r in rs))


def profiles():
    """Print generated UTF-8 sizes and logical cold loads, without timing any jobs."""
    screen()
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['rule','sites','tiles','changes','spacing','loads','source_bytes','source_sha256'])
    for i,row in enumerate(selected(),1):
        word = row['rule']
        points = [(x,y) for x,y,_,_ in trace(word,MOVES)]
        sites = len(set(points))
        if any(not (BOX[0]<=x<BOX[0]+BOX[2] and BOX[1]<=y<BOX[1]+BOX[3]) for x,y in points):
            raise ValueError('Departure outside the stored frame')
        ids = [(x-BOX[0])//16 + ((BOX[2]+15)//16)*((y-BOX[1])//16) for x,y in points]
        changed = {t for t in range(1,MOVES) if ids[t]!=ids[t-1]}
        states = checkpoints(word,i,sites)
        for step in sorted(set(STRIDES.values())):
            source = module(word,states,step).encode()
            loads = len(changed.union(range(0,MOVES,step)))
            writer.writerow([word,sites,len(set(ids)),len(changed),step,loads,len(source),
                             sha256(source).hexdigest()])


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--input',type=Path,default=HERE/'cross-benchmark.csv')
    group.add_argument('--run',action='store_true')
    group.add_argument('--profiles',action='store_true')
    args = cli.parse_args()
    if args.profiles:
        profiles()
    elif args.run:
        benchmark()
    else:
        report(validate(args.input))
