"""Factor the finite survey by physical drift. Reconstruct the literal sites."""
import argparse
from collections import Counter, defaultdict
import csv
from io import StringIO
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIELDS = 'rule,m,first,x,y,left,right,lo,stop,depth'.split(',')
HEADER = 'rule,m,T,p,dx,dy,first,x,y,lo,stop,count,digits'.split(',')


def read(name):
    with (HERE/name).open() as stream:
        return list(csv.DictReader(stream))


def factor(rows,info):
    """One line per coset of Z*d for one fixed word and multiplier.

    Floor division on one nonzero component picks a canonical label,
    even if that component is negative. Do not divide by the gcd of d.
    """
    lines = defaultdict(list)
    for r in rows:
        w = r['rule']
        if not w or set(w)-set('LR'):
            raise ValueError(w)
        t,p,dx,dy = info[w]
        m,a,x,y,l,u,i,b,j = (int(r[k]) for k in FIELDS[1:])
        if not (m>0 and j>=0 and 0<i<b<=p*m and l!=u and
                0<=l<len(w) and 0<=u<len(w) and (dx or dy)):
            raise ValueError(r)
        k = x//dx if dx else y//dy
        lines[w,m,x-k*dx,y-k*dy].append((k,a,i+j*m*p,b+j*m*p,l,u))
    for (w,m,x,y),group in lines.items():
        t,p,dx,dy = info[w]
        group.sort()
        k,a,i,b,_,_ = group[0]
        occupied = set()
        parts = []
        for h,start,lo,stop,l,r in group:
            n = h-k
            if (start,lo,stop)!=(a,i+n*p,b+n*p) or n in occupied:
                raise ValueError(('Misaligned interval or repeated site',w,m,x,y,n))
            occupied.add(n)
            parts.append(f'{n}:{l}:{r}')
        yield dict(zip(HEADER,(w,m,t,p,dx,dy,a,x+k*dx,y+k*dy,i,b,len(group),' '.join(parts))))


def parse(r):
    return [tuple(map(int,s.split(':'))) for s in r['digits'].split()]


def unpack(r):
    """Return depth and first-cycle offsets by division, not by lookup."""
    w = r['rule']
    m,t,p,dx,dy,a,x,y,i,b,count = (int(r[k]) for k in HEADER[1:-1])
    width = b-i
    q = m*p
    parts = parse(r)
    if (len(parts)!=count or parts[0][0]!=0 or width<=0 or
            any(u[0]>=v[0] for u,v in zip(parts,parts[1:]))):
        raise ValueError(r)
    for n,l,u in parts:
        depth,lo = divmod(i+n*p,q)
        if lo==0 or lo+width>q:
            raise ValueError(('Hit a passing start',w,m,x,y,n))
        yield w,m,a,x+n*dx,y+n*dy,l,u,lo,lo+width,depth


def csv_text(rows,header):
    out = StringIO()
    writer = csv.writer(out,lineterminator='\n')
    writer.writerow(header)
    writer.writerows(rows)
    return out.getvalue()


def residues(r):
    """Closed-form count of permitted residue classes of n modulo m."""
    p = int(r['p'])
    start = int(r['lo'])
    return int(r['m']) - ((start-1)%p+int(r['stop'])-start)//p


def verify():
    info = {r['rule']:tuple(int(r[k]) for k in ('T','p','dx','dy')) for r in read('gap-scan.csv')}
    raw = read('opposite-runs.csv')
    lines = list(factor(raw,info))
    rebuilt = defaultdict(list)
    stats = Counter()
    for r in lines:
        g = list(unpack(r))
        m,p = r['m'],r['p']
        q = m*p
        width = r['stop']-r['lo']
        step = [n for n,_,_ in parse(r)]
        pairs = {n:(l,u) for n,l,u in parse(r)}
        ids = set(n%m for n in step)
        for n,(_,right) in pairs.items():
            if n+m in pairs:
                if pairs[n+m][0]!=right:
                    raise ValueError(('Broken digit link',r,n))
                stats['linked']+=1
                stats['linked_long']+=m>1
        cap = residues(r)
        if (not len(ids)<=cap<=m or
                any(((r['lo']-1)//p+n)%m>=cap for n in ids)):
            raise ValueError(('Residue bound',r))
        if width>=p:
            # The explicit absent class from Span.missing, measured from
            # each occupied site and then translated to the base index.
            for n in step:
                absent = (q-(r['lo']+n*p)%q)//p
                if not 0<absent<m or (absent+n)%m in ids:
                    raise ValueError(('Missing class',r,n))
        stats['lines']+=1
        stats['sites']+=len(g)
        stats['multiple']+=len(g)>1
        stats['members']+=len(g) if len(g)>1 else 0
        stats['wide']+=width>=p
        stats['complete']+=len(ids)==m
        stats['saturated']+=len(ids)==cap
        stats['wide_saturated']+=width>=p and len(ids)==cap
        stats['changed']+=len({a[5:7] for a in g})>1
        stats['longest']=max(stats['longest'],len(g))
        for n,k,a,b in zip(step,step[1:],g,g[1:]):
            if k==n+1:
                stats['adjacent']+=1
                stats['cross']+=a[-1]!=b[-1]
        rebuilt[r['rule'],m].extend(g)
    def order(v):
        # Match corner_sweep.cpp. Its second pass visits the translated
        # tape when the left digit is zero. Tiles have side length 128.
        w,m,_,x,y,l = v[:6]
        if not l:
            x+=info[w][2]*m
            y+=info[w][3]*m
        return not l,x//128,y//128,y,x
    rows = [g for group in rebuilt.values() for g in sorted(group,key=order)]
    if csv_text(rows,FIELDS).encode()!=(HERE/'opposite-runs.csv').read_bytes():
        raise ValueError('Site reconstruction failed')
    return lines,stats


def data(lines):
    return csv_text(([r[k] for k in HEADER] for r in lines),HEADER)


def build():
    lines,_ = verify()
    if data(lines)!=(HERE/'drift-lines.csv').read_text():
        raise ValueError('Changed line records')
    packed = [[r[k] for k in HEADER[:-1]]+[parse(r)] for r in lines]
    template = (HERE/'drift_lines.html.in').read_text()
    return template.replace('@@LINES@@',json.dumps(packed,separators=(',',':')))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv',type=Path)
    parser.add_argument('--html',type=Path)
    args = parser.parse_args()
    lines,stats = verify()
    print(stats)
    if args.csv:
        with args.csv.open('x') as stream:
            stream.write(data(lines))
    if args.html:
        with args.html.open('x') as stream:
            stream.write(build())
