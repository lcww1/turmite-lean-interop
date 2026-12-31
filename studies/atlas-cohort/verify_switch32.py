"""Check the milestone, every loss and the explicit open handoff."""
import argparse
import csv
import re
from collections import Counter
import generate_switch32 as main
import generate_sweep32 as sweep
from verify_frontier import HERE, run, check_axioms
from verify_switch_guard import extremes

BASE = 'AtlasFrontier.SwitchGuard.'
ORDERS = ('SW','NW','SE','NE')


def fixtures():
    """The reader and the independent check use exactly the printed Lean records."""
    data = (main.TARGET/'Frontiers.lean').read_text()
    front = {}
    for key,name in zip(ORDERS, ('southwest','northwest','southeast','northeast')):
        src = data.split('def '+name+' : Marks :=')[1].split(']')[0]
        front[key] = [tuple(map(int,a)) for a in re.findall(r'\(\((-?\d+),(-?\d+)\),(\d+)\)',src)]
    table = (sweep.TARGET/'Table.lean').read_text()
    rows = []
    for line in table.splitlines():
        if not line.startswith('def r') or ' : Loss :=' not in line:
            continue
        key = ('NE' if 'true, true' in line else 'SE' if 'true, false' in line else
               'NW' if 'false, true' in line else 'SW')
        ref,x,y,k,t,a,b,u,v = map(int,re.findall(r'-?\d+',line))
        if ref!=t:
            raise ValueError(line)
        census = 2 if (x,y)==(-264,543) else 3
        rows.append((key,x,y,census,k,t,a,b,u,v))
    keys = re.findall(r'r(\d+(?:Away)?)',table.split('def rows :')[1].split(']')[0])
    if keys != [str(r[5])+('Away' if r[1:3]!=r[6:8] else '') for r in rows]:
        raise ValueError('Lean row order')
    if (len(rows)!=32 or Counter(r[3] for r in rows)!={2:1,3:31} or
            any(r[4]!=3 for r in rows) or len(set(keys))!=32 or
            len(set(r[5] for r in rows))!=31 or
            sorted(r[:4] for r in rows)!=sorted((c,*z) for c in front for z in front[c])):
        raise ValueError('Different lists')
    with (HERE/'losses32.csv').open() as f:
        saved=list(csv.reader(f))
    if (saved[0]!='corner x y count prior loss from_x from_y to_x to_y'.split() or
            saved[1:]!=[list(map(str,r)) for r in rows]):
        raise ValueError('CSV and Lean records differ')
    return front,rows


def independent():
    """Unbounded departure counts. Test both coordinates on every possible first entry."""
    front,rows=fixtures()
    word='LLLRLLRRLLLLRRR'
    turn=[-1 if c=='L' else 1 for c in word]
    x=y=h=0
    visits={}
    hits={(-264,543):[],(-265,542):[],(-265,543):[]}
    trace=[]
    pending={(r[1],r[2]):r for r in rows}
    seen=[]
    for t in range(34465580):
        z=x,y
        age=visits.get(z,0)
        if z in hits:
            hits[z].append(t)
        if t==33554432:
            if (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(182,354,2,881678,866650):
                raise ValueError('Checkpoint pose or populations')
            for visible in (False,True):
                for c,marks in zip(ORDERS,extremes(visits,z,visible)):
                    if [(a,b,visits.get((a,b),0)) for a,b in marks]!=front[c]:
                        raise ValueError((c,visible,marks))
        # The union of the 32 dominating quadrants misses this open rectangle.
        if t>33554432 and not (-437<x<440 and -121<y<214):
            for site,r in list(pending.items()):
                c,a,b,_,k,loss,u,v,p,q=r
                if z==site or (x<a if c[1]=='E' else x>a) or (y<b if c[0]=='N' else y>b):
                    continue
                if ((t,prior,z,visits[site])!=(loss,(u,v),(p,q),k+(prior==site)) or
                        (prior!=site and ((a==x)+(b==y)!=1 or (a==x)!=(t%2==1)))):
                    raise ValueError((t,prior,z,r))
                seen.append(loss)
                del pending[site]
        if 34465559<=t<=34465562:
            trace.append((z,h,age%15))
        prior=z
        visits[z]=age+1
        h=(h+turn[age%len(word)])%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if (pending or seen!=[r[5] for r in rows] or
            hits[-264,543]!=[32687411,32687415,34465559,34465579] or
            hits[-265,542][:4]!=[32687393,32687397,32687401,34465561] or
            hits[-265,543][0]!=34465562 or
            trace!=[((-264,543),3,2),((-264,542),2,7),((-265,542),3,3),((-265,543),0,0)]):
        raise ValueError((seen,hits,trace))
    print('Trajectory agrees through 34,465,579, including all 32 first losses and the 17-step return.')


def regenerate():
    fixtures()
    for gen,hand,expected in [
            (main, 'Bands Checkpoint Entries Frontiers Northwest Northeast Southwest Southeast',
             (280,270,4471)),
            (sweep, 'Census Chain Square Twins Table '+' '.join('Group'+str(i) for i in range(1,12)),
             (58,56,913))]:
        seen=set()
        parts=blocks=0
        for name,source in gen.generated():
            if name in seen or (gen.TARGET/(name+'.lean')).read_bytes()!=source.encode():
                raise ValueError('Mismatch '+name)
            seen.add(name)
            parts+=source.count('theorem part')
            blocks+=name.startswith('Block')
        if ((len(seen),blocks,parts)!=expected or
                seen|set(hand.split())!={p.stem for p in gen.TARGET.glob('*.lean')}):
            raise ValueError((gen.TARGET,len(seen),blocks,parts))
        print(gen.TARGET.name,'matched',len(seen),'modules and',parts,'intervals',flush=True)


def proofs(fresh=False):
    run(HERE,'lake','build','Switch32','Sweep32')
    groups = {
        'Switch32':'nextFour checked checkpoint endpoint each census remaining join_tail candidate histories previous',
        'Twins':'odd even consecutive counts from_pair census25 loss26',
        'Survey32':'nw ne sw se',
        'Step32':'totals translated at32 safe conditional ready complete combined',
        'Loss32':('order final_two complete_of sharp_of interval finish complete correct sharp last '
                  'trace joint saturation update unchanged prior departures fresh return17 remaining join_tail candidate')
    }
    names=[BASE+a+'.'+b for a,bs in groups.items() for b in bs.split()]
    names.extend(BASE+'Loss32.test'+str(r[5])+('Away' if r[1:3]!=r[6:8] else '') for r in fixtures()[1])
    names.extend(BASE+m+'.checked' for m in (*main.NAMES,sweep.NAME))
    names.extend('AtlasFrontier.Events.Loss.'+n for n in ['witness','sound'])
    names.extend('TurmiteInterop.Itinerary.Corner.'+n for n in
                 ('Extreme.loss_iff Extreme.unique_remote Extreme.unchanged Extreme.together_iff '
                  'Joint.outer Joint.departure Joint.gap Joint.unit_side Joint.update Extreme.third_iff Joint.count Joint.distance_count DoubleStep.change DoubleStep.counts no_three Joint.at_head Joint.follows Joint.next_read').split())
    check_axioms(HERE,['Sweep32'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Sweep32')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical',action='store_true',help='also simulate from blank in Python')
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args=parser.parse_args()
    regenerate()
    if args.numerical:
        independent()
    proofs(args.fresh)
