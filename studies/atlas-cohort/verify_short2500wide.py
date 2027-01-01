"""Regenerate and audit two proof-carrying blank-board entries."""
import argparse
from bisect import bisect_left, insort
from collections import Counter
import csv
from hashlib import sha256
from math import gcd
from pathlib import Path
import subprocess

import generate_short2500wide as gen

HERE = Path(__file__).resolve().parent
TABLE = HERE/'short-2500-wide.csv'


def regenerate():
    generated = set(gen.OUT.glob('Period*.lean'))|set(gen.OUT.glob('L*.lean'))
    count = 0
    for period in gen.CASES:
        for name,text in gen.sources(period):
            f = gen.OUT/(name+'.lean')
            if f.read_bytes()!=text.encode():
                raise ValueError('Regeneration differs at '+name)
            generated.remove(f)
            count+=1
    if generated:
        raise ValueError('Extra generated files '+str(generated))
    print('Matched',count,'generated files')


def runs(path,d):
    """Slide ordered multisets, independently of the generator's deques."""
    n = len(path)
    ma = [Counter(int(a) for a in axis) for axis in
          ((z.real for z in path),(z.imag for z in path))]
    xs,ys = (sorted(m) for m in ma)
    prior = None
    for i,z in enumerate(path):
        current = (xs[0],ys[0],xs[-1],ys[-1])
        if prior!=current:
            if i:
                yield start,i,prior
            start,prior=i,current
        for a,keys,counts,v in [(int(z.real),xs,ma[0],int(d.real)),
                                (int(z.imag),ys,ma[1],int(d.imag))]:
            counts[a]-=1
            if counts[a]==0:
                del counts[a]
                keys.pop(bisect_left(keys,a))
            if a+v not in counts:
                insort(keys,a+v)
            counts[a+v]+=1
    yield start,n,prior


def audit_row(row,proposal):
    """Independent single-cell replay. Read twice through the candidate cycle."""
    w = row['rule']
    t,p,dx,dy = [int(row[k]) for k in ('clock','period','dx','dy')]
    d = complex(dx,dy)
    a = int(row['position'])
    if (w in (w+w)[1:-1] or not dx or proposal['group']!='first' or
            [int(proposal[k]) for k in ('T','p','dx','dy','replay')]!=[t,p,dx,dy,t+p]):
        raise ValueError('Incorrect candidate metadata')
    board,rows,path = {},[],[]
    z,h = 0j,1j
    mismatch=[None]*3
    for i in range(t+2*p):
        c=board.get(z,0)
        if i==t:
            start=board.copy()
        if i==t+p:
            later=board.copy()
        if a-1<=i<t+p:
            rows.append((z,h,c))
        if t<=i<t+p:
            path.append(z)
        if i>=a-1+p:
            old,g,k=rows[i-p-a+1]
            if old+d!=z:
                mismatch[:]=[i-p]*3
            elif h!=g:
                mismatch[1:]=[i-p]*2
            elif k!=c:
                mismatch[2]=i-p
        board[z]=(c+1)%len(w)
        h *= 1j if w[c]=='L' else -1j
        z += h
    if mismatch!=[a-1,a,t-1]:
        raise ValueError('Mismatched cut times '+str(mismatch))
    for k in range(2,gcd(p,dx,dy)+1):
        if p%k==dx%k==dy%k==0 and k*(path[p//k]-path[0])==d:
            raise ValueError('Missing scaled-displacement obstruction')
    classes = Counter((int(z.real)%abs(dx),int(z.real*dy-z.imag*dx)) for z in path)
    m = min(classes.values())
    alt = next(i for i in range(1,len(w)) if (w+w)[i:i+m]==w[:m])
    prev = rows[t-a][0]
    face = rows[t-a+1][1]
    windows = list(runs(path,d))
    west,south,east,north=windows[0][2]
    def inside(z,box):
        x,y,r,s=box
        return x<=z.real<=r and y<=z.imag<=s
    def between(z):
        return min(west,west+dx)<=z.real<=max(east,east+dx) and \
               min(south,south+dy)<=z.imag<=max(north,north+dy)
    diffs = {z for z in start.keys()|{u-d for u in later} if start.get(z,0)!=later.get(z+d,0)}
    # Both drifts are oblique. Clip to their entire forward quadrant.
    relevant = {z for z in diffs if
                (z.real>=west if dx>0 else z.real<=east) and
                (z.imag>=south if dy>0 else z.imag<=north)}
    if (len(relevant)!=int(proposal['quadrant_conflicts']) or
            any(not between(z) for z in relevant)):
        raise ValueError('Unexpected conflict inventory')
    failures=[]
    for lo,hi,b in windows:
        if any(inside(z,b) for z in relevant):
            failures.extend(range(lo,hi))
        for z in relevant:
            z-=d
            while between(z):
                if inside(z,b):
                    raise ValueError('A later cycle has a conflict')
                z-=d
    wait=len(failures)
    if (failures!=list(range(wait)) or proposal['failures']!=f'{t}-{t+wait-1}'
            or proposal['gaps']!='0'):
        raise ValueError('Wrong failure interval')
    expected=[w,w,1,p,dx,dy,m,alt,'flexible',t,a,a+1,t+wait,wait,len(windows),
              1+2*(abs(dx)+abs(dy)),int(prev.real),int(prev.imag),
              {1j:'N',1:'E',-1j:'S',-1:'W'}[face],int((d/face).real),
              west,south,east-west+1,north-south+1,str(inside(prev,windows[0][2])).lower()]
    if list(map(str,expected))!=list(row.values()):
        raise ValueError('Incorrect export '+str(expected))
    print(w,'through',t+2*p,'moves,',len(classes),'classes,',len(windows),'runs,',
          len(relevant),'conflicts,',wait,'failed starts')


def names(rows):
    result = ['roster','pruning','clocks','both','saturated','Scan.trace','Scan.sound','Scan.certify',
              'Sparse.state_at','Sparse.paired','Sparse.inventory','Sparse.stack',
              'Bounds.support','Bounds.inventory','Hulls.Span.append','Hulls.Span.shifted','Hulls.interval','Rolling.sound',
              'Rolling.jumps_eq','Rolling.collect','Prune.exactHeight','Prune.clears','Prune.delays',
              'Test.least','Test.classify','certify']
    for row in rows:
        w = row['rule']
        result += [w+'.'+name for name in
                   ('summary','coverage','steps','jumps','rolling','clear','delays','allStrips',
                    'boundary','conflicts','excludes','evidence','entry')]
    return ['AtlasFrontier.Short2500Wide.'+n for n in result]


def atlas_check(rows,atlas):
    digest = 'd5b4f89c3a1a5db031ed1c7ce98b5d17b053a82dbb8d36f229969f190ffeca20'
    if sha256(atlas.read_bytes()).hexdigest()!=digest:
        raise ValueError('Expected Atlas 538579e data/highways.csv')
    with atlas.open() as stream:
        lookup={r['rule']:r for r in csv.DictReader(stream)}
    for r in rows:
        source=lookup[r['rule']]
        fields={'period':'least_period','dx':'dx','dy':'dy','trace':'trace_rule',
                'position':'path_onset','pose':'pose_onset','clock':'full_onset'}
        if any(r[k]!=source[v] for k,v in fields.items()):
            raise ValueError('Different Atlas record '+r['rule'])
    print('Matched the two pinned Atlas rows')


def verify(numerical=False,fresh=False,atlas=None):
    with TABLE.open() as stream:
        rows=list(csv.DictReader(stream))
    with (HERE/'next-2500000.csv').open() as stream:
        plan=[r for r in csv.DictReader(stream) if int(r['p']) in gen.CASES]
    if [r['rule'] for r in rows]!=[r['rule'] for r in plan] or len(plan)!=2:
        raise ValueError('Unexpected roster')
    if atlas:
        atlas_check(rows,atlas)
    regenerate()
    for row,proposal in zip(rows,plan):
        audit_row(row,proposal)
    if numerical:
        return
    from verify_frontier import run,check_axioms
    run(HERE,'lake','build','Short2500Wide','Short16.Emit')
    csv_text=run(HERE,'lake','env','lean','--run','Short2500WideExport.lean',
                 stdout=subprocess.PIPE).stdout
    if csv_text!=TABLE.read_text():
        raise ValueError('The Lean export differs from '+TABLE.name)
    check_axioms(HERE,['Short2500Wide'],names(rows))
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Short2500Wide')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='pinned Atlas data/highways.csv')
    options=parser.add_mutually_exclusive_group()
    options.add_argument('--numerical',action='store_true',help='skip Lean and only check proposals')
    options.add_argument('--fresh',action='store_true',help='recheck the entire import closure')
    args=parser.parse_args()
    verify(args.numerical,args.fresh,args.atlas)
