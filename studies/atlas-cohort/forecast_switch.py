"""Audit the numerical scan and compare it with the checked losses.

The clock, site AND direction identify a loss. Several losses can have
the same clock. This script certifies no extremal distances in Lean.
"""
from collections import Counter
import csv
from pathlib import Path
import subprocess
import tempfile

from verify_switch24 import HERE, fixtures

T=25165824


def compare(stream):
    front,rows=fixtures()
    marks={}
    observed={}
    count=remote=0
    max_distance=Counter()
    maxima={}
    multiple={}
    previous=-1
    when=-1
    hits=[]
    loss_clocks=two_sites=two_orders=0
    for row in csv.DictReader(stream):
        event,clock,order,x,y,n,u,v,a,b,away,distance=row.values()
        t=int(clock)
        if t<previous:
            raise ValueError('Unordered event')
        previous=t
        z=(order,int(x),int(y))
        if event=='mark':
            if z in marks.setdefault(t,{}):
                raise ValueError('Repeated site within order')
            marks[t][z]=int(n)
            observed[t]={}
            continue
        if event!='loss' or int(n)>3:
            raise ValueError(row)
        if t!=when:
            hits=[]
            when=t
            loss_clocks+=1
        if len(hits)>=2:
            raise ValueError(('Too many simultaneous losses',t))
        if hits:
            c,px,py,moved=hits[0]
            if t==1:
                if (px,py)!=z[1:] or c==order or moved or int(away):
                    raise ValueError('First step')
                two_orders+=1
            else:
                if c!=order or (px,py)==z[1:] or int(away)+moved!=1:
                    raise ValueError(('Corner or site mismatch',t))
                two_sites+=1
        hits.append((*z,int(away)))
        count+=1
        if t in (14019719,14068753,14161953):
            multiple.setdefault(t,[]).append((z,int(n),tuple(map(int,(u,v,a,b)))))
        if int(away):
            remote+=1
            if max_distance[int(n)]<int(distance):
                max_distance[int(n)]=int(distance)
                maxima[int(n)]=t
        for clock,sites in marks.items():
            if z in sites:
                if int(n)<sites[z] or (clock==T and int(n)!=sites[z]):
                    raise ValueError(('Intervening visits',clock,t,z))
                observed[clock][z]=(*z,int(n),t,*map(int,(u,v,a,b)))
    if previous!=62357192 or (count,remote)!=(808600,396137):
        raise ValueError('Incomplete scan')
    if marks[T]!={(s,x,y):n for s in front for x,y,n in front[s]}:
        raise ValueError('Wrong frontier')
    if sorted(observed[T].values(),key=lambda r:r[4])!=rows:
        raise ValueError('Mismatch with Lean records')
    if max_distance!={1:684,2:686,3:684} or maxima!={1:14068753,2:14161953,3:14019719}:
        raise ValueError((max_distance,maxima))
    if set(multiple[14019719])!={(('SE',354,329),3,(353,-355,354,-355)),
                                (('SE',353,-355),0,(353,-355,354,-355))}:
        raise ValueError('Simultaneous loss')
    if (loss_clocks,two_sites,two_orders)!=(801691,6908,1):
        raise ValueError('Wrong event counts')
    print('Numerical only.',count,'site and direction losses,',remote,'from elsewhere')
    print(loss_clocks,'loss clocks,',two_sites,'with two sites and',two_orders,'with two orders')
    for k in sorted(maxima):
        print('Count',k,'largest observed distance',max_distance[k],'first at',maxima[k])
    print('Time, active, subsequently lost, of these from elsewhere, last loss observed')
    for t,active in marks.items():
        lost=list(observed[t].values())
        print(t,len(active),len(lost),sum(r[1:3]!=r[5:7] for r in lost),
              max((r[4] for r in lost),default='–'))


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'forecast'
        data=Path(d)/'events.csv'
        subprocess.run(['c++','-O3','-std=c++17',HERE/'forecast_switch.cpp','-o',exe],check=True)
        with data.open('wb') as out:
            subprocess.run([exe],stdout=out,check=True)
        with data.open() as f:
            compare(f)
