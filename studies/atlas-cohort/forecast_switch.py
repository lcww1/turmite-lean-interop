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

from verify_switch32 import fixtures as fixture32

from verify_switch40 import fixtures as fixture40
from verify_switch48 import fixtures as fixture48
from verify_switch56 import fixtures as fixture56

T=25165824
NEXT=33554432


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
    odd=even=quick=consecutive=0
    previous_pair=-2
    previous_order=previous_count=None
    prior_run=0
    pairs={}
    census,preview=41943040,50331648
    for row in csv.DictReader(stream):
        event,clock,order,x,y,n,u,v,a,b,away,distance,latest=row.values()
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
            c,px,py,moved,k,last=hits[0]
            if t==1:
                if (px,py)!=z[1:] or c==order or moved or int(away):
                    raise ValueError('First step')
                two_orders+=1
            else:
                if c!=order or (px,py)==z[1:] or int(away)+moved!=1:
                    raise ValueError(('Corner or site mismatch',t))
                two_sites+=1
                if t>census:
                    pairs[t]={(c,px,py),(order,int(x),int(y))}
                age,source_count=(t-last,int(n)) if moved else (t-int(latest),k)
                if t==previous_pair+1:
                    if order!=previous_order or prior_run==2:
                        raise ValueError(('Consecutive pairs',t))
                    if (previous_count,source_count)!=(3,0):
                        raise ValueError(('Consecutive source counts',t,previous_count,source_count))
                    consecutive+=1
                    prior_run=2
                else:
                    prior_run=1
                previous_pair,previous_order=t,order
                previous_count=source_count
                if age<3:
                    raise ValueError(('Remote visit too late',t))
                if t>=4:
                    odd+=age%2
                    even+=1-age%2
                    ax,ay=(px,py) if moved else z[1:]
                    if (abs(ax-int(a))+abs(ay-int(b)))%2!=age%2:
                        raise ValueError(('Distance against parity',t,age))
                    if source_count!=(3 if age%2 else 0):
                        raise ValueError(('Count against parity',t,age,source_count))
                quick+=age==3
        hits.append((*z,int(away),int(n),int(latest)))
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
    front32,rows32=fixture32()
    if marks[NEXT]!={(s,x,y):n for s in front32 for x,y,n in front32[s]}:
        raise ValueError('Wrong second frontier')
    if sorted(observed[NEXT].values())!=sorted(r[:3]+r[4:] for r in rows32):
        raise ValueError('Mismatch with Lean records for the second frontier')
    front40,rows40=fixture40()
    if marks[census]!={(s,x,y):n for s in front40 for x,y,n in front40[s]}:
        raise ValueError('Wrong third frontier')
    if sorted(observed[census].values())!=sorted(r[:3]+r[4:10] for r in rows40):
        raise ValueError('Mismatch with Lean records for the third frontier')
    front48,rows48=fixture48()
    if marks[preview]!={(s,x,y):n for s in front48 for x,y,n in front48[s]}:
        raise ValueError('Wrong fourth frontier')
    if sorted(observed[preview].values())!=sorted(r[:3]+r[4:10] for r in rows48):
        raise ValueError('Mismatch with Lean records for the fourth frontier')
    def report(clock):
        answer=[]
        for c,x,y,k,t,u,v,p,q in sorted(observed[clock].values()):
            if (x,y,k)!=(u,v,3):
                raise ValueError(('Unexpected source',clock,t))
            if t in pairs and pairs[t]!={(c,x,y),(c,p+q-v,q-p+u)}:
                raise ValueError(('Unexpected companion',clock,t))
            answer.append((c,t in pairs))
        return answer
    if report(census)!=[(r[0],r[-1]==0) for r in sorted(rows40)] or report(preview)!=report(census):
        raise ValueError('Mismatch in the ordered pairs and singles')
    clocks=sorted(r[4] for r in observed[preview].values())
    if (len(marks[preview]),len(clocks),clocks[0],clocks[16],clocks[17],clocks[-1])!=(
            31,31,50332095,50352142,52330140,52332729):
        raise ValueError('Unexpected next sweep')
    print('Same distribution of 16 pairs and 15 singles in corner and increasing x order.')
    print('At 50,331,648 there are 17 early and 14 late landings. Gap',clocks[17]-clocks[16])
    # Compare the earlier 32-site forecast with the completed replay.
    following=58720256
    extra=('NW',-309,602)
    forecast=observed[following]
    times=sorted(r[4] for r in forecast.values())
    if (len(marks[following])!=32 or sorted(marks[following].values())!=[1]+31*[3] or
            marks[following].get(extra)!=1 or len(set(times))!=32 or
            times[0]!=58724958 or times[-1]!=58750130 or
            sum(t in pairs for t in times)!=16 or
            forecast[extra]!=(*extra,1,58732216,-310,601,-310,602) or
            [k for k,v in forecast.items() if v[1:3]!=v[5:7]]!=[extra] or
            pairs.get(52337058)!={('NW',-289,622),('NW',-288,623)} or
            pairs.get(52337059)!={('NW',-289,623),('NW',-290,581)}):
        raise ValueError('Changed forecast for the next 32 sites or ending pairs')
    front56,rows56=fixture56()
    if marks[following]!={(s,x,y):n for s in front56 for x,y,n in front56[s]}:
        raise ValueError('Wrong fifth frontier')
    if sorted(forecast.values())!=sorted(r[:3]+r[4:10] for r in rows56):
        raise ValueError('Mismatch with Lean records for the fifth frontier')
    if {r[5] for r in rows56 if r[-1]==0}!=set(times).intersection(pairs):
        raise ValueError('Different paired losses')
    print('At 58,720,256 the 32 losses match the proof, including the remote loss at 58,732,216.')

    if max_distance!={1:684,2:686,3:684} or maxima!={1:14068753,2:14161953,3:14019719}:
        raise ValueError((max_distance,maxima))
    if set(multiple[14019719])!={(('SE',354,329),3,(353,-355,354,-355)),
                                (('SE',353,-355),0,(353,-355,354,-355))}:
        raise ValueError('Simultaneous loss')
    if (loss_clocks,two_sites,two_orders)!=(801691,6908,1):
        raise ValueError('Wrong event counts')
    if (odd,even,quick,consecutive)!=(6275,632,6257,371):
        raise ValueError('Wrong gap or pair counts')
    print('Numerical only.',count,'site and direction losses,',remote,'from elsewhere')
    print(loss_clocks,'loss clocks,',two_sites,'with two sites and',two_orders,'with two orders')
    print('From landing 4 onwards',odd,'odd gaps and',even,'even gaps')
    print(quick,'three-move gaps including step 3,',consecutive,'consecutive pairs with source counts 3 then 0')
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
