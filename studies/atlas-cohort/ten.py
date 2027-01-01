"""Read, validate and explore the physical symbol comparisons in Ten."""
from collections import Counter, defaultdict
from io import StringIO
from pathlib import Path
import csv

HERE = Path(__file__).resolve().parent
WORD = 'LLRRRLLRLRLLLRR'
T, P = 9620165, 172


def require(test, reason):
    if not test:
        raise ValueError(reason)


def encode(header, rows):
    out = StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(header.split())
    writer.writerows(rows)
    return out.getvalue()


def split(output):
    """Turn a TenExport run into small, reproducible CSV files."""
    spans, hits, marks, absent = [], [], [], []
    starts, gaps, ms, shares = {}, defaultdict(list), defaultdict(set), defaultdict(list)
    for kind, *line in csv.reader(output.splitlines()):
        v = tuple(map(int, line))
        if kind == 'first':
            require(v[0] not in starts, v)
            starts[v[0]] = v[1]
        elif kind == 'gap':
            gaps[v[0]].append(f'{v[1]}-{v[2]}')
        elif kind == 'span':
            spans.append(v)
        elif kind == 'hit':
            hits.append(v)
            ms[v[0]].add(v[2])
        elif kind == 'share':
            shares[v[0]].append(f'{v[1]}:{v[2]}')
        elif kind == 'absent':
            if absent and absent[-1][1] == v[0]:
                absent[-1][1] += 1
            else:
                absent.append([v[0],v[0]+1])
        elif kind == 'mark':
            marks.append(v)
        else:
            raise ValueError(kind)
    require(list(starts) == list(range(1,26)) and len(marks) == 10, 'first/marks')
    require(len(spans) == 72 and len(hits) == 7793, 'missing export')
    require(len(absent)==6 and sum(b-a for a,b in absent)==964,'including waits')
    return {
        'ten-failures.csv': encode('lo stop',absent),
        'ten-spans.csv': encode('lo stop west north multipliers shared',
            [(*v, ' '.join(map(str, sorted(ms[v[0]]))), ' '.join(shares[v[0]])) for v in spans]),
        'ten-sites.csv': encode('lo stop m copy x y left right', hits),
        'ten-schedule.csv': encode('m first gaps', [(m, a, ' '.join(gaps[m])) for m,a in starts.items()])
    }


def read(name):
    with (HERE/name).open() as f:
        yield from csv.DictReader(f)


def data():
    first, gaps = {}, {}
    for row in read('ten-schedule.csv'):
        m = int(row['m'])
        first[m] = int(row['first'])
        gaps[m] = [tuple(map(int,s.split('-'))) for s in row['gaps'].split()]
    require(list(first)==list(range(1,26)) and sum(map(len,gaps.values())) == 25,'schedule')
    by_span = {}
    for r in read('ten-spans.csv'):
        a,b,x,y = (int(r[t]) for t in ('lo','stop','west','north'))
        active = list(map(int,r['multipliers'].split()))
        sites = [tuple(map(int,z.split(':'))) for z in r['shared'].split()]
        by_span[a] = dict(a=a,b=b,x=x,y=y,ms=active,shared=sites,hits=[])
    for r in read('ten-sites.csv'):
        a,b,m,j,x,y,l,h = map(int,r.values())
        s = by_span[a]
        require(s['b']==b and m in s['ms'] and j>=0 and 0<=l<15 and 0<=h<15 and l!=h,r)
        s['hits'].append((m,j,x,y,l,h))
    spans = list(by_span.values())
    table, copies = [], Counter()
    for s in spans:
        a,b,ms = s['a'], s['b'], s['ms']
        require(a==len(table) and b>a,'span coverage')
        for i in range(a,b):
            require(ms==[m for m,v in gaps.items() if any(l<=i<r for l,r in v)], ('active',i))
        table.extend([s]*(b-a))
        z = defaultdict(set)
        for m,j,x,y,l,r in s['hits']:
            require((x,y) not in z[m], ('duplicate',a,m,x,y))
            z[m].add((x,y))
            copies[j] += b-a
        require(sorted(z)==ms, ('groups',a))
        shared = set.intersection(*z.values()) if ms else set()
        require(shared==set(s['shared']) and len(shared)==len(s['shared']), ('intersection',a))
    require(len(table)==3096 and len(spans)==72 and sum(len(s['ms']) for s in table)==12728,'coverage')
    require(copies=={0:349052,1:10304,2:78}, copies)
    forecast=[r for r in read('shared-scan.csv') if r['rule']==WORD]
    overlaps=[]
    for r in forecast:
        a,b = int(r['lo']),int(r['stop'])
        rows = table[a:b]
        ms = list(map(int,r['multipliers'].split()))
        counts = [len(s['shared']) for s in rows]
        fixed = set.intersection(*(set(s['shared']) for s in rows))
        require(all(s['ms']==ms for s in rows) and len(ms)>1, ('lags',a))
        require((len(ms),10,len(ms)*(b-a),sum(len(s['hits']) for s in rows),
                 counts.count(0),min(counts),max(counts))==tuple(int(r[k]) for k in
                 'count maximum tests disagreements no_common minimum_sites maximum_sites'.split()), r)
        require(' '.join(f'{x}:{y}' for x,y in sorted(fixed))==r['fixed'],('fixed',a))
        overlaps.extend(range(a,b))
    require(len(forecast)==30 and overlaps==[i for i,s in enumerate(table) if len(s['ms'])>1],
            'overlaps')
    absent = [[int(r['lo']),int(r['stop'])] for r in read('ten-failures.csv')]
    no_cell = [i for a,b in absent for i in range(a,b)]
    require(len(no_cell)==964 and len(absent)==6 and no_cell==[
        i for i,s in enumerate(table) if (i<P or not s['shared']) and i<2754], 'including waits')
    return dict(first=first,gaps=gaps,spans=spans,absent=absent)


def physical(d):
    """Separate full-box simulation, independent of the wedge and the sweep.

    Keep only x columns on or beyond the lower path bound at T. All nonzero
    support further east is included. Compare boxes until both are clear.
    """
    wanted = {i+q for s in d['spans'] for i in range(s['a'],s['b'])
              for q in [0, *(P*m for m in s['ms'])]}
    # Inspect the first 25 multiples, including those still waiting.
    # The unbounded extension is proved by Ten.waiting_clash.
    waits = {i: ([3] if i<P else [m for m,a in d['first'].items() if i<a])
             for s in d['spans'] if s['shared'] for i in range(s['a'],s['b'])}
    wanted.update(i+P*m for i,ms in waits.items() for m in ms)
    quiet = {i: ([3,5] if i<28 else [9,15] if i<716 else [25])
             for s in d['spans'] if not s['ms'] for i in range(s['a'],s['b'])}
    wanted.update(i+P*m for i,ms in quiet.items() for m in ms)
    x=y=heading=0
    board={}
    path=[]
    tape={}
    for t in range(T+max(wanted)+1):
        if t>=T:
            require(x>=101 and y>=-97,'path bounds')
            if t==T:
                east = max(113 + 2*(max(wanted)//P), max(a for a,b in board))
                north = max(b for a,b in board)
                columns = [bytearray(north+98) for _ in range(east+1-101)]
                for (a,b),v in board.items():
                    if a>=101 and b>=-97:
                        columns[a-101][b+97] = v
            path.append((x,y))
            if t-T in wanted:
                tape[t-T] = tuple(map(bytes, columns))
        p=(x,y)
        n=board.get(p,0)
        heading=(heading+(1 if WORD[n]=='R' else -1))%4
        v=(n+1)%len(WORD)
        if v:
            board[p]=v
        else:
            del board[p]
        if t>=T:
            require(x<=east and y<=north,'support')
            columns[x-101][y+97]=v
        x+=(0,1,0,-1)[heading]
        y+=(1,0,-1,0)[heading]
    require(all(path[k+P]==(x+2,y+2) for k,(x,y) in enumerate(path[:-P])),'path')
    blank = bytes(north+98)
    tests=pairs=0
    for s in d['spans']:
        for i in range(s['a'],s['b']):
            found=[]
            for m in s['ms'] or quiet[i]:
                q,step=P*m,2*m
                left,right=tape[i],tape[i+q]
                xx,yy=zip(*path[i:i+q])
                w,e,b,n=min(xx),max(xx),min(yy),max(yy)
                require((w,n)==(s['x'],s['y']+step-2),('edges',i,m))
                tests+=bool(s['ms'])
                for j,o in enumerate(range(0,east-w+1,step)):
                    lo,hi=b+o+97,min(n+o,north)+98
                    for a in range(w+o,min(e+o,east)+1):
                        c=left[a-101]
                        u=right[a+step-101] if a+step<=east else blank
                        for t in range(lo,hi):
                            l,r=c[t],u[t+step] if t+step<len(u) else 0
                            if l!=r:
                                found.append((m,j,a,t-97,l,r))
            if not s['ms']:
                groups=[{(x,y) for k,j,x,y,l,r in found if k==m} for m in quiet[i]]
                require(all(groups) and all(i<d['first'][m] for m in quiet[i]),('quiet',i))
                if i<716:
                    require(not set.intersection(*groups),('disjoint',i))
                else:
                    require(((134,-9) if i<2846 else (136,-7)) in groups[0],('last',i))
                continue
            require(sorted(found)==sorted(s['hits']),('comparison',i))
            pairs+=len(found)
    require((tests,pairs)==(12728,359434),(tests,pairs))
    tested = changed = 0
    for s in d['spans']:
        if not s['shared']:
            continue
        for i in range(s['a'],s['b']):
            if i<P and len(s['ms'])>=2:
                changed+=1
            # Use successive groups of physical departures to update the
            # full bounding box, independently of the diagonal criterion.
            a=b=10**8
            e=n=-10**8
            end=i
            for m in waits[i]:
                q,step=P*m,2*m
                xx,yy=zip(*path[end:i+q])
                end=i+q
                a,e,b,n=min(a,min(xx)),max(e,max(xx)),min(b,min(yy)),max(n,max(yy))
                for x,y in s['shared']:
                    inside=any(a+o<=x<=e+o and b+o<=y<=n+o for o in range(0,x-a+1,step))
                    l=tape[i][x-101][y+97]
                    r=tape[i+q][x+step-101][y+step+97] if x+step<=east and y+step<=north else 0
                    if i<P:
                        require(i<d['first'][3] and not (inside and l!=r),('counterexample',i,m,x,y))
                    else:
                        require(a<=x<=e and b<=y<=n and l!=0 and r==0,('wait',i,m,x,y))
                    tested+=1
    require((len(quiet),sum(map(len,quiet.values())))==(242,298),'waiting only')
    require((changed,tested)==(78,92528),('changed witnesses',changed,tested))
    print('Verified 298 full-box comparisons at the 242 starts with waits alone.')
    print(f'Checked {tested:,} additional physical comparisons for initial waits.')
    print('Full-box replay matched all 359,434 unequal pairs in 12,728 tests.')


def build():
    import json
    payload=json.dumps(data(),separators=(',',':'))
    return (HERE/'ten.html.in').read_text().replace('@@DATA@@',payload)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    args.output.write_text(build())
