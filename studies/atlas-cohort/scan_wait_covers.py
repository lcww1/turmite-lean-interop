"""Minimum number of waits erasing the interrupted intersection at 2,000 starts.

Numerical follow-up to scan_waits. See COVERS.md for the infinite tail and the
independent replay. This does not prove the proposed observation onsets.
"""
import argparse
from collections import Counter
from io import StringIO
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

from scan_waits import HERE, fields, read, require, simulate, write

PAIR = 'LRLRLRRLRRRLLRL'


def cover(f,i,sites):
    box = f.box(i)
    cuts = {}
    for m in range(1,f.bound+1):
        if i < f.first[min(m,f.limit)]:
            cuts[m] = frozenset(z for z in sites if f.why(box,m,z))
    # The last comparison represents all larger m. Its membership, partner
    # and waiting status have stabilised by the bound in scan_waits.Field.
    first = min(cuts)
    single = next((m for m,s in cuts.items() if len(s)==len(sites)),None)
    if single:
        return first,(single,)
    require(f.word==PAIR and sites==[(469,198),(470,198)],(f.word,i))
    nonempty = {m:s for m,s in cuts.items() if s}
    require(nonempty=={22:{sites[1]},23:{sites[0]}},(i,nonempty))
    require(f.bound in cuts and f.bound>23 and not cuts[f.bound],i)
    a,b = next((a,b) for a,b in combinations(nonempty,2)
               if len(cuts[a]|cuts[b])==len(sites))
    return first,(a,b)


def independent(f,rows):
    """Original physical coordinates and boards, every finite comparison.

    Directly step from blank, and record the first block and each partner
    symbol at T+mp. Equality persists under the matched writes. Compute the
    actual tight hulls and enumerate the forward copies meeting each site.
    """
    x = y = h = 0
    board,trace,labels = {},[],{}
    sites = {z for _,_,zs in rows for z in zs}
    entry = {}
    for j in range(f.t+f.bound*f.p+max(r[0] for r in rows)+1):
        k = j-f.t
        c = board.get((x,y),0)
        if k>=0:
            if k%f.p==0 and k//f.p<=f.bound:
                m = k//f.p
                for a,b in sites:
                    labels[a,b,m] = board.get((a+m*f.dx,b+m*f.dy),0)
                if k==0 and f.word==PAIR:
                    entry = {z:v for z,v in board.items() if v and sum(z) in (667,668)}
            if k>=f.p:
                a,b,g,r = trace[k-f.p]
                require((a+f.dx,b+f.dy,g,r)==(x,y,h,c),(f.word,k))
            trace.append((x,y,h,c))
        board[x,y] = (c+1)%len(f.word)
        h = (h+(1 if f.word[c]=='R' else -1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    if f.word==PAIR:
        require(min(x+y for x,y,_,_ in trace[:f.p])==690,f.word)
        hits = {(x,y):v for (x,y),v in entry.items()
                if x>=469 and (198-y)%2==0 and y<=198}
        require(hits=={(469,198):1,(470,198):1,(471,196):2,
                       (513,154):4,(514,154):1,(515,152):1},hits)
    for i,selected,zs in rows:
        # All three displacements have nonzero components.
        hull = trace[i:i+f.p]
        x0,y0 = min(t[0] for t in hull),min(t[1] for t in hull)
        x1,y1 = max(t[0] for t in hull),max(t[1] for t in hull)
        for m in range(1,f.bound+1):
            if i>=f.first[min(m,f.limit)]:
                continue
            lo = x0+min(0,(m-1)*f.dx),y0+min(0,(m-1)*f.dy)
            hi = x1+max(0,(m-1)*f.dx),y1+max(0,(m-1)*f.dy)
            for a,b in zs:
                u,v = a,b
                result = 'outside'
                while ((u>=lo[0] if f.dx>0 else u<=hi[0]) and
                       (v>=lo[1] if f.dy>0 else v<=hi[1])):
                    if lo[0]<=u<=hi[0] and lo[1]<=v<=hi[1]:
                        result = 'equal' if labels[a,b,0]==labels[a,b,m] else ''
                        break
                    u -= m*f.dx
                    v -= m*f.dy
                require(result==f.why(f.box(i),m,(a,b)),(f.word,i,m,a,b))
                if len(selected)==2:
                    require(result==('equal' if m==(23 if a==469 else 22) else ''),(i,m,a,b,result))
    print('Direct replay matched',f.word,len(rows),'starts and',f.bound,'multipliers')


def survey(direct):
    source = [r for r in read('waits-intervals.csv') if r['shared'] and not r['with_waits']]
    words = {r['rule'] for r in source}
    cases = ''.join(' '.join(r[k] for k in ('rule','T','p','dx','dy'))+'\n'
                    for r in read('gap-scan.csv') if r['rule'] in words)
    with TemporaryDirectory() as work:
        raw = simulate(Path(work),'gap_blank',cases,'--field')
    out,totals = [],Counter()
    for f in fields(StringIO(raw)):
        rows = []
        words.remove(f.word)
        for r in source:
            if r['rule']!=f.word:
                continue
            sites = [tuple(map(int,z.split(':'))) for z in r['shared'].split()]
            for i in range(int(r['lo']),int(r['stop'])):
                first,choice = cover(f,i,sites)
                rows.append((i,choice,sites))
                totals[len(choice),first==choice[0]] += 1
                data = dict(rule=f.word,interrupted=r['interrupted'],shared=r['shared'],
                            first_wait=first,minimum=len(choice),cover=' '.join(map(str,choice)))
                if out and out[-1]['stop']==i and all(out[-1][k]==v for k,v in data.items()):
                    out[-1]['stop'] += 1
                else:
                    out.append(dict(lo=i,stop=i+1,**data))
        require(len({i for i,_,_ in rows})==len(rows),f.word)
        if direct:
            independent(f,rows)
    require(not words and totals=={(1,True):1010,(1,False):630,(2,False):360},totals)
    require([(r['lo'],r['stop']) for r in out if r['minimum']==2]==[(5060,5310),(5320,5430)],out)
    return sorted(out,key=lambda r:(r['rule'],r['lo']))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct',action='store_true',help='also replay all three walks from blank')
    parser.add_argument('--write',action='store_true',help='regenerate the reference table')
    args = parser.parse_args()
    data = write(survey(args.direct)).encode()
    path = HERE/'wait-covers.csv'
    if args.write:
        path.write_bytes(data)
    require(data==path.read_bytes(),path)
    print('2,000 losses. First wait suffices at 1,010. Later singleton at 630. Forced pair at 360.')
