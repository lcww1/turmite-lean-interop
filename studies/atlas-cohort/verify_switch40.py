"""Check the milestone, every loss and the explicit open handoff."""
import argparse
import csv
import json
import re
import subprocess
from collections import Counter
import generate_switch40 as main
import generate_sweep40 as sweep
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
        rows.append((key,x,y,k,k,t,a,b,u,v))
    keys = re.findall(r'r(\d+)',table.split('def rows :')[1].split(']')[0])
    if keys != [str(r[5]) for r in rows] or keys != sorted(set(keys)):
        raise ValueError('Lean row order')
    long,short = [list(map(int,re.findall(r'\d+',x))) for x in
                  re.findall(r'\[([0-9, ]+)\]',table.split('def lag')[1])]
    rows=[(*r,14 if r[5] in long else 6 if r[5] in short else 0) for r in rows]
    if (len(rows)!=31 or any(r[4]!=3 or r[1:3]!=r[6:8] for r in rows) or
            Counter(r[-1] for r in rows)!={0:16,6:11,14:4} or
            sorted(r[:4] for r in rows)!=sorted((c,*z) for c in front for z in front[c])):
        raise ValueError('Different lists')
    with (HERE/'losses40.csv').open() as f:
        saved=list(csv.reader(f))
    if (saved[0]!='corner x y count prior loss from_x from_y to_x to_y blocker_lag'.split() or
            saved[1:]!=[list(map(str,r)) for r in rows]):
        raise ValueError('CSV and Lean records differ')
    return front,rows


def local_window():
    """Read the numerical example directly from the statement checked by Lean."""
    src=(sweep.TARGET/'Contrast.lean').read_text()
    text=src.split('def pattern : Side × List (List Nat) := (.west,',1)[1].split(')',1)[0]
    rows=json.loads(text)
    if (len(rows)!=9 or any(len(line)!=9 or any(type(n)!=int or n not in range(15)
            for n in line) for line in rows)):
        raise ValueError('Malformed 9 by 9 pattern')
    return rows


def independent():
    """Unbounded departure counts. Test both coordinates on every possible first entry."""
    front,rows=fixtures()
    word='LLLRLLRRLLLLRRR'
    turn=[-1 if c=='L' else 1 for c in word]
    x=y=h=0
    visits={}
    recent={}
    window=local_window()
    pending={(r[1],r[2]):r for r in rows}
    seen=[]
    lost=set()
    for t in range(44072757):
        z=x,y
        age=visits.get(z,0)
        if t==5885 and (z!=(15,2) or (14,-2) not in visits or (14,-1) in visits or
                        (14,0) in visits or (14,1) not in visits):
            raise ValueError('Gap example')
        if t in (459603,3740693):
            tile=[[visits.get((x+i,y+j),0)%15 for i in range(-4,5)] for j in range(4,-5,-1)]
            if tile!=window or h!=3:
                raise ValueError(('Local phases or heading',t))
        if 459600<=t<459604:
            recent[t%16]=z,age%15
        if t==459604:
            if (z!=(-66,86) or
                    any(i<=-66 and j>=85 and (i,j)!=(-66,85) for i,j in visits) or
                    any(i==-65 and j>86 for i,j in visits) or
                    [recent[(t-i)%16] for i in (4,3,2,1)]!=[
                        ((-64,86),0),((-65,86),0),((-65,85),3),((-66,85),3)]):
                raise ValueError('Earlier paired northwest square')
        if t==3740316 and z!=(-172,36):
            raise ValueError('Distant blocker')
        if 3740690<=t<3740694:
            recent[t%16]=z,age%15
        if t==3740694:
            if (z!=(-173,-19) or (-172,36) not in visits or
                    any((-172,j) in visits for j in range(-18,36)) or
                    any(i<=-173 and j>=-20 and (i,j)!=(-173,-20) for i,j in visits) or
                    [recent[(t-i)%16] for i in (4,3,2,1)]!=[
                       ((-171,-19),0),((-172,-19),0),((-172,-20),3),((-173,-20),3)]):
                raise ValueError('Contrasting northwest square')
        if t==41943040:
            if (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(156,-52,2,976543,958703):
                raise ValueError('Checkpoint pose or populations')
            for visible in (False,True):
                for c,marks in zip(ORDERS,extremes(visits,z,visible)):
                    if [(a,b,visits.get((a,b),0)) for a,b in marks]!=front[c]:
                        raise ValueError((c,visible,marks))
        # All four dominating quadrants for all rows miss this rectangle.
        if t>41943040 and not (-460<x<463 and -144<y<237):
            for site,r in list(pending.items()):
                c,a,b,_,k,loss,u,v,p,q,lag=r
                if z==site or (x<a if c[1]=='E' else x>a) or (y<b if c[0]=='N' else y>b):
                    continue
                if (t,prior,z,visits[site],age)!=(loss,(u,v),(p,q),k+1,0):
                    raise ValueError((t,prior,z,r))
                dx,dy=p-a,q-b
                A=(p+dy,q-dx)
                B=(a+dy,b-dx)
                E=(p+2*dy,q-2*dx)
                F=(A[0]+dx,A[1]+dy)
                # A fresh landing cannot have occurred earlier. All sites in
                # this ray are distinct from the head and from A.
                blocked=any((i==A[0] and dy*(j-A[1])>0) if dy else
                            (j==A[1] and dx*(i-A[0])>0) for i,j in visits)
                if blocked!=bool(lag) or (lag and recent[(t-lag)%16][0]!=F):
                    raise ValueError(('wrong blocker',r))
                if [recent[(t-i)%16] for i in (4,3,2,1)]!=[
                        (E,3 if lag else 0),(A,0),(B,3),(site,3)]:
                    raise ValueError(('approach',r))
                if not lag:
                    if visits[A]!=1:
                        raise ValueError(('companion rank',r))
                    lost.add(A)
                lost.add(site)
                seen.append(loss)
                del pending[site]
        if t>=44048778:
            recent[t%16]=z,age%15
        if t==44072756 and (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(
                -274,608,0,980629,962278):
            raise ValueError('Last loss pose or populations')
        prior=z
        visits[z]=age+1
        h=(h+turn[age%len(word)])%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if pending or seen!=[r[5] for r in rows] or len(lost)!=47:
        raise ValueError((seen,pending,len(lost)))
    print('Blank trajectory agrees through 44,072,756 including all 31 clocks and 47 losses.')


def regenerate():
    fixtures()
    for gen,hand,expected in [
            (main, 'Band0 Band1 Band2 Band3 Band4 Band5 Bands Checkpoint Frontiers Northwest Northeast Southwest Southeast',
             (473,457,7634)),
            (sweep, 'Census Chain Check Contrast Gap5886 Local Table '+' '.join('Group'+str(i) for i in range(1,12)),
             (134,130,2121))]:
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


def replay(modules=None):
    """A second pass over these studies only, against built imports.

    leanchecker treats a root module name as a prefix. Name each leaf
    explicitly and invoke the same replay function on the two roots.
    """
    if modules is None:
        modules = sorted(f'{root.name}.{f.stem}' for root in (main.TARGET,sweep.TARGET)
                         for f in root.glob('*.lean'))
        if len(modules)!=638:
            raise ValueError('Review the set of replay targets')
    for i in range(0,len(modules),6):
        batch=modules[i:i+6]
        report=run(HERE,'lake','env','leanchecker','--verbose',*batch,
                   stdout=subprocess.PIPE).stdout.splitlines()
        if sorted(report)!=sorted('replaying '+m for m in batch):
            raise ValueError(('Unexpected checker targets',batch,report[:10]))
        print('Replayed',i+len(batch),'of',len(modules),'components',flush=True)
    output=run(HERE,'lake','env','lean','ReplaySwitch40.lean',stdout=subprocess.PIPE).stdout
    if output.splitlines()!=['replayed Switch40','replayed Sweep40']:
        raise ValueError(output)
    print(output,end='')


def proofs(fresh=False):
    run(HERE,'lake','build','Switch40','Sweep40')
    groups = {
        'Switch40':'checked checkpoint endpoint each census remaining join_tail candidate histories',
        'Survey40':'nw ne sw se',
        'Step40':'totals translated at40 safe conditional ready complete combined',
        'Contrast':'gap blocker square single double identical square_pair same_ray no_window',
        'Gap5886':'trace guard gap single',
        'Loss40':('order totals complete_of sharp_of interval finish complete correct sharp '
                  'read_sound verified Evidence.fresh Evidence.classify Evidence.predict contrast exact_losses read_iff '
                  'endpoint remaining join_tail candidate')
    }
    names=[BASE+a+'.'+b for a,bs in groups.items() for b in bs.split()]
    names.extend(BASE+'Loss40.test'+str(r[5]) for r in fixtures()[1])
    names.extend(BASE+m+'.checked' for m in (*main.NAMES,*sweep.NAMES))
    names.extend('AtlasFrontier.Events.Loss.'+n for n in ['witness','sound'])
    names.extend('TurmiteInterop.Itinerary.Corner.'+n for n in
                 'Extreme.unique_order Flank.corners Flank.outside Flank.clear Flank.losses'.split())
    check_axioms(HERE,['Sweep40'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Sweep40')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical',action='store_true',help='also simulate from blank in Python')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay',action='store_true',help='replay all 640 new modules against imports')
    mode.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args=parser.parse_args()
    regenerate()
    if args.numerical:
        independent()
    proofs(args.fresh)
    if args.replay:
        replay()
