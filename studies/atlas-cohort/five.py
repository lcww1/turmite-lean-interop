"""Build the offline five-interruption reader and its data by literal replay."""
import argparse
from collections import Counter
import csv
from io import StringIO
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORD = 'LRLRRLRRLRRLRLL'
T, P = 905365, 610
VISITS = {(-72,59):[670879], (-71,59):[670878], (-112,14):[439984]}


def check(test, label):
    if not test:
        raise ValueError(label)


def simulate():
    x = y = h = 0
    tape, snapshots, trace, path = {}, {}, [], []
    history = {c:[] for c in VISITS}
    needed = {T+i+m*P for i in range(3016,3048) for m in (0,3,4,5,6,7)}
    for t in range(T+44*P):
        if t == T:
            entrance = tape.copy()
        if t in needed:
            # No peak box or forward translate can go east of this column.
            snapshots[t] = {z:v for z,v in tape.items() if z[0] <= -70}
        z = x,y
        a = tape.get(z,0)
        if z in history:
            history[z].append(t)
        if t >= T-5:
            trace.append((x,y,h,a))
        if t >= T:
            path.append(z)
        h = (h+(1 if WORD[a]=='R' else -1)) % 4
        if a == 14:
            del tape[z]
        else:
            tape[z] = a+1
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    check(history==VISITS,'departures')
    for n,offset in ((2,-4),(3,-3),(4,0)):
        def same(i):
            a,b = trace[i], trace[i+P]
            return (a[0]-7,a[1]-5,*a[2:n]) == b[:n]
        check(not same(4+offset) and all(same(i) for i in range(5+offset,len(trace)-P)),
              'earlier clock')
    return entrance, snapshots, path, trace[5:5+P]


def rowset(filename):
    with (HERE/filename).open() as f:
        return [r for r in csv.DictReader(f) if r['rule']==WORD]


def schedule(b,path):
    # Use every nonzero site outside the strip, independently of the Lean marks.
    sites = [(x,y) for x,y in b if x<=-39 and y<=106 and 7*y-5*x<873]
    check(len(sites)==11070,'side support')
    marks = []
    for x,y in sorted(sites,key=lambda c:(c[0],-c[1])):
        if not marks or y>marks[-1][1]:
            marks.append((x,y))
    check(len(marks)==18,'extrema')
    # For each column limit store the largest y anywhere to its west (inclusive).
    ymax = {e:max(y for x,y in sites if x<=e) for e in range(-122,-38)}
    check(min(x for x,_ in sites)==-122,'west limit')
    rows, counts, gaps = [], Counter(), []
    for m in range(1,32):
        u = 7*m
        # Slide the whole m-period path, with no phase table.
        xs,ys = map(Counter,zip(*path[100:100+P*m]))
        spans = [[0,100]]
        for i in range(100,13*P):
            e,s = max(xs),min(ys)
            check(e<=-39,'east bound')
            if any(ymax[e-u*j]>=s-5*m*j for j in range((e+122)//u+1)):
                if i==spans[-1][1]:
                    spans[-1][1] += 1
                else:
                    spans.append([i,i+1])
            for col,a,c in zip((xs,ys),path[i],path[i+P*m]):
                col[a] -= 1
                if not col[a]:
                    del col[a]
                col[c] += 1
        check(e < -122 and spans[-1][1]<=7420,'coverage')
        rows.append([m,spans[0][1],spans[1:]])
        for a,c in spans[1:]:
            gaps.append((m,a,c))
            counts.update(range(a,c))
    old = rowset('gap-blank.csv')[0]
    text = ' '.join(str(m)+':0-'+str(first)+''.join(f':{a}-{c}' for a,c in spans)
                    for m,first,spans in rows if m==1 or spans)
    check(text==old['schedules'] and int(old['limit'])==31,'gap-blank.csv')
    check(gaps==[(int(r['m']),int(r['lo']),int(r['stop'])) for r in rowset('opposite-scan.csv')],
          'opposite-scan.csv')
    check(len(gaps)==17 and sum(counts.values())==13600 and len(counts)==5508 and
          Counter(counts.values())=={1:1536,2:1188,3:1480,4:1272,5:32} and
          sorted(i for i,n in counts.items() if n==5)==list(range(3016,3048)), 'peak')
    return marks,rows


def peak_tests(snapshots,path):
    tests = []
    common = None
    for i in range(3016,3048):
        for m in range(3,8):
            t = T+i
            x,y = zip(*path[i:i+m*P])
            w,e,s,n = min(x),max(x),min(y),max(y)
            check(e==(-70 if i<3036 else -71 if i<3038 else -72) and s==74-5*m,'corner')
            b,r = snapshots[t], snapshots[t+m*P]
            dx,dy = -7*m,-5*m
            hits,digits = [],[]
            # Literal tight copies at the two starting times. Stop when both
            # tapes are exhausted to the west. Include at least three digits.
            j = 0
            left = min(min(b)[0],min(r)[0])
            while e+j*dx>=left or j<3:
                east,south = e+j*dx,s+j*dy
                digits.append(b.get((east,south),0))
                for a in range(w+j*dx,east+1):
                    for c in range(south,n+j*dy+1):
                        l,u = b.get((a,c),0),r.get((a+dx,c+dy),0)
                        if l==u:
                            continue
                        if a in (w+j*dx,east) and c in (south,n+j*dy):
                            check(a==east and c==south and m!=7,'corner identity')
                        hits.append([j,a,c,l,u])
                j += 1
            check([0,-72,59,1,0] in hits,'missing witness')
            if m==3:
                check(hits==[[0,-72,59,1,0]]+([[0,-71,59,1,0]] if i<3038 else []),'third')
            witnesses = {(a,c) for _,a,c,_,_ in hits}
            common = witnesses if common is None else common & witnesses
            tests.append([i,m,w,e,s,n,*digits[:3],hits])
    check(common=={(-72,59)} and len(tests)==160,'common')
    return tests


def data():
    board,snapshots,path,trace = simulate()
    marks,rows = schedule(board,path)
    tests = peak_tests(snapshots,path)
    return dict(marks=marks,rows=rows,tests=tests,trace=trace)


def receipt(d):
    f = StringIO()
    out = csv.writer(f,lineterminator='\n')
    out.writerow('start,m,lag,west,east,south,north,tip0,tip1,tip2,clashes,latest_copy'.split(','))
    for i,m,*r,hits in d['tests']:
        out.writerow([T+i,m,P*m,*r,len(hits),max(h[0] for h in hits)])
    return f.getvalue()


def build(d=None):
    d = d or data()
    # Coalesce identical geometry within the three peak stretches.
    payload = {k:d[k] for k in ('rows','marks')}
    payload['path'] = [t[:2] for t in d['trace']]
    payload['tests'] = []
    for i,m,*r in d['tests']:
        if i in (3016,3036,3038):
            payload['tests'].append([i,m,*r])
        else:
            start = 0 if i < 3036 else 5 if i < 3038 else 10
            check(payload['tests'][start+m-3][2:]==r,'different geometry')
    return (HERE/'five.html.in').read_text().replace('@@DATA@@',json.dumps(payload,separators=(',',':')))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    d = data()
    check((HERE/'peaks-five.csv').read_text()==receipt(d),'receipt')
    args.output.write_text(build(d))
