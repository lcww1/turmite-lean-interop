"""Numerical control for the next study. No assertion about untested lags."""
from collections import Counter
import csv
from scan_shared import HERE,require

WORD='LLRRRLLRLRLLLRR'
T,P=9620165,172
CASES=[(266,range(2,5)),(438,range(2,5)),(610,range(2,5)),(2674,range(5,15))]


def snapshots():
    wanted={i+m*P for a,ms in CASES for i in range(a,a+78) for m in [0,*ms]}
    x=y=h=0
    board={}
    path=[]
    tape={}
    furthest=0
    for t in range(T+max(wanted)+1):
        if t>=T:
            path.append((x,y))
            if t-T in wanted:
                # Freeze sparse rows only near the tested boxes.
                if not tape:
                    west=min(a for a,b in path)
                    south=min(b for a,b in path)
                require(x>=west and y>=south,'region')
                tape[t-T]={u:v for u,v in board.items() if u[0]>=west and u[1]>=south}
                furthest=max(furthest,max(a for a,b in board))
        z=x,y
        read=board.get(z,0)
        h=(h+(1 if WORD[read]=='R' else -1))%4
        if read+1==len(WORD):
            del board[z]
        else:
            board[z]=read+1
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    require(all(a>=west and b>=south for a,b in path),'coverage')
    require(all((a+2,b+2)==path[i+P] for i,(a,b) in enumerate(path[:-P])),'trace')
    return path,tape,furthest


def disagreements(path,tape,furthest,i,m):
    q=P*m
    left,right=tape[i],tape[i+q]
    x,y=zip(*path[i:i+q])
    w,e,s,n=min(x),max(x),min(y),max(y)
    d=2*m
    sites=set()
    for h in range(0,furthest-w+1,d):
        for a in range(w+h,e+h+1):
            for b in range(s+h,n+h+1):
                if left.get((a,b),0)!=right.get((a+d,b+d),0):
                    sites.add((a,b))
    return sites


def compare():
    path,tape,furthest=snapshots()
    with (HERE/'shared-scan.csv').open() as f:
        data={int(r['lo']):r for r in csv.DictReader(f) if r['rule']==WORD}
    with (HERE/'opposite-runs.csv').open() as f:
        runs=[tuple(int(r[k]) for k in 'm first lo stop depth x y'.split())
              for r in csv.DictReader(f) if r['rule']==WORD]
    tests=0
    for a,ms in CASES:
        expected=data[a]
        require(list(ms)==list(map(int,expected['multipliers'].split())) and
                int(expected['stop'])==a+78,'case')
        intersection=None
        counts=Counter()
        pairs=0
        for i in range(a,a+78):
            sites=[]
            for m in ms:
                est={(x,y) for lag,u,b,c,j,x,y in runs if lag==m
                     and any(b<=i-u-k*m*P<c for k in range(j+1))}
                actual=disagreements(path,tape,furthest,i,m)
                require(est==actual and actual,(i,m))
                sites.append(actual)
                pairs+=len(actual)
                tests+=1
            common=set.intersection(*sites)
            counts[len(common)]+=1
            intersection=common if intersection is None else intersection&common
        require((pairs,counts[0],min(counts),max(counts))==
                tuple(int(expected[k]) for k in ('disagreements','no_common','minimum_sites','maximum_sites')),a)
        require(' '.join(f'{x}:{y}' for x,y in sorted(intersection))==expected['fixed'],a)
        print(a,a+78,pairs,dict(counts),sorted(intersection))
    require(tests==1482,'tests')


if __name__=='__main__':
    compare()
