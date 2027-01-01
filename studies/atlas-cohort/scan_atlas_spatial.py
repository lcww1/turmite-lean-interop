"""Check the three successive spatial period reductions on the pinned Atlas.

The CSV traces describe one translating block. Three larger blocks have no
CSV in this release, so we replay their printed words directly from blank.
This is a finite comparison, conditional on the proposed clocks and drifts.
"""
import argparse
from array import array
from collections import Counter,defaultdict
import csv
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys

from scan_spatial368 import changes


def phase_mask(word,count):
    """Bit i records whether the first count turns also occur from phase i."""
    m = min(count,len(word))
    return sum(1<<i for i in range(len(word)) if (word+word)[i:i+m]==word[:m])


def profile(w,p,d,rows):
    # Each row has d columns, one for each residue along the primitive direction.
    # Only rows meeting the path are needed since all others are constant.
    masks = [phase_mask(w,m) for m in range(len(w)+1)]
    def least():
        for k in range(1,d):
            if d%k==0 and all(all(line[i]==line[i-k] for i in range(k,d)) for line in rows):
                return k
        return d
    if any(len(line)!=d for line in rows) or sum(map(sum,rows))!=p:
        raise ValueError('Missing visits for '+w)
    mult = least()
    classes = nforced = 0
    for line in rows:
        for i,n in enumerate(line):
            if n:
                classes += 1
                line[i] = masks[min(n,len(w))]
                nforced += line[i]==1
            else:
                line[i] = masks[0]
    phases = least()
    for line in rows:
        for i,m in enumerate(line):
            line[i] = int(m==1)
    forced = least()
    if d%mult or mult%phases or phases%forced:
        raise ValueError('Inconsistent period divisibility')
    return dict(rule=w,period=p,ordered=d,multiplicity=mult,phases=phases,forced=forced,
                classes=classes,nforced=nforced)


def large(w,t,p,u,v):
    """Replay with 64 by 64 tiles. An unallocated tile starts all zero."""
    if abs(u)!=abs(v) or not u:
        raise ValueError('Expected diagonal drift')
    d = abs(u)
    slope = v//u
    tiles = defaultdict(lambda:bytearray(4096))
    strips = defaultdict(lambda:array('I',[0])*d)
    x=y=h=0
    right = [1 if a=='R' else -1 for a in w]
    after = [(n+1)%len(w) for n in range(len(w))]
    for i in range(t+p):
        if i==t:
            start = x,y,h
        if i>=t:
            strips[y-slope*x][x%d] += 1
        tile = tiles[x>>6,y>>6]
        j = (x&63)+64*(y&63)
        n = tile[j]
        tile[j] = after[n]
        h = (h+right[n])%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    if (x-u,y-v,h)!=start:
        raise ValueError('Unexpected endpoint for '+w)
    return profile(w,p,d,list(strips.values()))


def traced(path,u,v):
    # Choose one representative per full drift class. The order of columns
    # is the cycle of the primitive shift, including empty classes.
    d = gcd(u,v)
    def key(x,y):
        q = x//u if u else y//v
        return x-q*u,y-q*v
    counts = Counter(key(x,y) for x,y in path)
    rows = []
    while counts:
        x,y = next(iter(counts))
        rows.append([counts.pop(key(x+k*(u//d),y+k*(v//d)),0) for k in range(d)])
    return rows


def scan(directory):
    catalogue = directory/'highways.csv'
    if sha256(catalogue.read_bytes()).hexdigest()!='d5b4f89c3a1a5db031ed1c7ce98b5d17b053a82dbb8d36f229969f190ffeca20':
        raise ValueError('Expected Atlas 538579e')
    with catalogue.open() as f:
        rows = list(csv.DictReader(f))
    trace_files = {}
    digest = sha256()
    for word in sorted({r['trace_rule'] for r in rows}):
        f = directory/'traces'/(word+'.csv')
        if f.is_file():
            trace_files[word] = f
            digest.update(word.encode()+b'\x00'+sha256(f.read_bytes()).digest())
    if digest.hexdigest()!='18b48d3efa8c80c8d9d2eee9af2480f58f791ad9d068ec45ec0c865259511dce':
        raise ValueError('Trace files differ from the pinned release')
    for r in rows:
        w,trace = r['rule'],r['trace_rule']
        t,p,u,v = map(int,[r['full_onset'],r['least_period'],r['dx'],r['dy']])
        if trace in trace_files:
            with trace_files[trace].open() as f:
                path = [(int(z['x']),int(z['y'])) for z in csv.DictReader(f)]
            data = profile(w,p,gcd(u,v),traced(path,u,v))
        else:
            data = large(w,t,p,u,v)
        yield dict(**data,primitive=int((w+w).find(w,1)==len(w)),
                   trace_rule=trace,source='trace' if trace in trace_files else 'replay')


def factors(n):
    """Count prime factors with multiplicity."""
    if n<=0:
        raise ValueError('Expected positive period')
    count = 0
    p = 2
    while p*p<=n:
        if n%p:
            p += 1
        else:
            n //= p
            count += 1
    return count+int(n>1)


def audit(data):
    """Apply the necessary divisibility test in Spatial.Stages.triple."""
    prim = [r for r in data if r['primitive']]
    for label,group,expected in [
            ('all',data,{():3707,(1,):904,(3,):172,(2,):87,(2,3):4,(1,2):3,(1,3):3}),
            ('primitive',prim,{():3694,(1,):889,(3,):170,(2,):82,(1,3):3,(2,3):3,(1,2):2})]:
        counts = Counter(map(changes,group))
        if counts!=expected:
            raise ValueError('Changed distribution for '+label)
        print(label,len(group),counts,file=sys.stderr)
    possible = [r for r in data if factors(r['ordered'])>=3]
    retained = [r for r in possible if r['multiplicity']<r['ordered']
                and factors(r['multiplicity'])>=2]
    if (len(possible)!=92 or len(retained)!=7 or any(changes(r)!=(1,) for r in retained)):
        raise ValueError('Changed triple filter')
    print('At least three factors',len(possible),'retaining at least two after first reduction',
          len(retained),file=sys.stderr)
    for r in retained:
        print(r['rule'],r['ordered'],r['multiplicity'],r['phases'],r['forced'],file=sys.stderr)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('atlas',type=Path,help='Atlas 538579e data directory')
    parser.add_argument('--all',action='store_true',help='include rows with fewer than two reductions')
    args = parser.parse_args()
    data = list(scan(args.atlas))
    out = csv.DictWriter(sys.stdout,data[0].keys(),lineterminator='\n')
    out.writeheader()
    for row in data:
        if args.all or len(changes(row))>=2:
            out.writerow(row)
    audit(data)
