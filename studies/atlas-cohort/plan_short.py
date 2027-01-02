"""Reconstruct the short list before or after verifying its 62 members."""
import argparse
from prior_cut import before_2500
import csv
from collections import Counter
from io import StringIO
from pathlib import Path

from generate_profiles import hull, simulate

HERE = Path(__file__).resolve().parent


def inspect(r):
    w = r['rule']
    t,p,u,v = [int(r[k]) for k in ('T','p','dx','dy')]
    path,diff,_,end = simulate(w,t,p,u,v)
    # Compare both sides of the proposed observation boundary.
    def observations():
        x=y=h=0
        cells={}
        for i in range(t+p+1):
            a=cells.get((x,y),0)
            if i in (t-1,t,t+p-1,t+p):
                yield x,y,h,a
            h=(h+(-1 if w[a]=='L' else 1))%4
            cells[x,y]=(a+1)%len(w)
            x+=(0,1,0,-1)[h]
            y+=(1,0,-1,0)[h]
    prev,start,later,stop=observations()
    def translated(z):
        return z[0]+u,z[1]+v,z[2],z[3]
    if translated(start)!=stop or translated(prev)==later or end!=stop[:3]:
        raise ValueError('Incorrect event boundary')
    # Check every exact departure ray against the finite conflict set.
    def key(z):
        x,y=z
        j=x//u if u else y//v
        return (x-j*u,y-j*v),j
    first={}
    for z in path:
        k,j=key(z)
        first[k]=min(first.get(k,j),j)
    for z in diff:
        k,j=key(z)
        if k in first and j>=first[k]:
            raise ValueError('Departure ray conflict')
    double=path+[(a+u,b+v) for a,b in path]
    boxes=[hull(double[i:i+p]) for i in range(p)]
    runs=1+sum(a!=b for a,b in zip(boxes,boxes[1:]))
    cap=1+2*(abs(u)+abs(v))
    if runs>cap or r['gaps']!='0':
        raise ValueError('Unexpected geometry')
    delay=int(r['failures'].split('-')[-1])-t+1 if r['failures'] else 0
    return dict(rule=w,T=t,p=p,dx=u,dy=v,replay=t+p,box_runs=runs,run_bound=cap,
                minimum=min(Counter(key(z)[0] for z in path).values()),
                permanent_delay=delay)


def forecast(ledger):
    with (HERE/'gap-scan.csv').open() as f:
        scan={r['rule']:r for r in csv.DictReader(f)}
    with ledger.open() as f:
        rows=list(csv.DictReader(f))
    before_2500(rows)
    finished={r['rule'] for r in rows if r['study']=='Short 62'}
    todo=[r for r in rows if r['priority']=='4' and
          (r['blank_status']=='survey only' or r['rule'] in finished or r['study'] in ('Short 38','LR powers','Short 26','Rigid short','Joint wraps','Short 25','Rigid 25','Gap return','Short 30','Rigid 30','Short 16','Rigid 16','Short 18','Rigid 18','Short 19','Rigid 19','Through 350k','Through 508349','Through 700k','Through 1M','Through 1.3M','Through 1.6M','Corner switch','Through 2M','Gain finish','Period 328'))]
    if len(rows)!=4880 or len({r['rule'] for r in rows})!=4880 or len(todo)!=810:
        raise ValueError('Expected a 4,880-row ledger with the original 810 candidates recoverable')
    plan=[]
    for r in todo:
        rec=scan.get(r['rule'])
        if not rec or int(rec['T'])+int(rec['p'])>5000:
            continue
        x=inspect(rec)
        if r['primitive']!='1' or r['outcome']!='flexible' or x['minimum']!=int(r['min_visits']):
            raise ValueError(r['rule'])
        plan.append(x)
    plan.sort(key=lambda r:(r['replay'],r['rule']))
    if len(plan)!=62 or sum(x['replay'] for x in plan)!=136354:
        raise ValueError('Changed work estimate')
    if finished and finished!={x['rule'] for x in plan}:
        raise ValueError('Completed cases differ from the original selection')
    s=StringIO()
    writer=csv.DictWriter(s,fieldnames=plan[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(plan)
    print(len(plan),'rows',sum(x['p'] for x in plan),'departures',
          sum(x['box_runs'] for x in plan),'box runs',sum(x['run_bound'] for x in plan),'bound')
    return s.getvalue()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    args=parser.parse_args()
    if forecast(args.ledger)!=(HERE/'short-62.csv').read_text():
        raise ValueError('Forecast changed')
