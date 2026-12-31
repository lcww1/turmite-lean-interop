"""Check the milestone, every loss and the explicit open handoff."""
import argparse
import csv
import generate_interval48 as intervals
import re
import subprocess
from collections import Counter
import generate_switch48 as main
import generate_sweep48 as sweep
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
            Counter(r[-1] for r in rows)!={0:16,6:12,14:3} or
            sorted(r[:4] for r in rows)!=sorted((c,*z) for c in front for z in front[c])):
        raise ValueError('Different lists')
    with (HERE/'losses48.csv').open() as f:
        saved=list(csv.reader(f))
    if (saved[0]!='corner x y count prior loss from_x from_y to_x to_y blocker_lag'.split() or
            saved[1:]!=[list(map(str,r)) for r in rows]):
        raise ValueError('CSV and Lean records differ')
    return front,rows


def gap_table():
    """Read the formal difference table, with an empty list for a pure entry."""
    data=(sweep.TARGET/'Changes.lean').read_text().split('def log : List Change := [')[1].split('def changes')[0]
    rows=[]
    for line in data.splitlines():
        if not line.strip():
            continue
        t,x,y,*prior=map(int,re.findall(r'-?\d+',line))
        if ',true,false,' in line:
            order='SE'
        elif ',false,true,' in line:
            order='NW'
        else:
            raise ValueError('Unrecognised order')
        if len(prior) not in (0,2):
            raise ValueError(line)
        rows.append((t,order,(x,y),{tuple(prior)} if prior else set()))
    if len(rows)!=10 or sum(bool(r[-1]) for r in rows)!=8:
        raise ValueError('Wrong number of entries')
    with (HERE/'changes48.csv').open() as f:
        saved=list(csv.reader(f))
    if saved!=['time corner new_x new_y lost_x lost_y'.split()]+[
            list(map(str,[t,c,x,y,*next(iter(old),('',''))])) for t,c,(x,y),old in rows]:
        raise ValueError('CSV and Lean difference table differ')
    return rows


def independent():
    """Unbounded departure counts. Test both coordinates on every possible first entry."""
    front,rows=fixtures()
    word='LLLRLLRRLLLLRRR'
    turn=[-1 if c=='L' else 1 for c in word]
    x=y=h=0
    visits={}
    recent={}
    active={}
    changes=[]
    ending=[]
    pending={(r[1],r[2]):r for r in rows}
    seen=[]
    lost=set()
    for t in range(52337060):
        z=x,y
        age=visits.get(z,0)
        if t==50331648:
            if (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(168,566,0,1029654,1009948):
                raise ValueError('Checkpoint pose or populations')
            for visible in (False,True):
                for c,marks in zip(ORDERS,extremes(visits,z,visible)):
                    if [(a,b,visits.get((a,b),0)) for a,b in marks]!=front[c]:
                        raise ValueError((c,visible,marks))
            active={c:{(a,b) for a,b,_ in front[c]} for c in ORDERS}
        if t>50331648 and not age:
            for corner,sites in active.items():
                sx=1 if corner[1]=='E' else -1
                sy=1 if corner[0]=='N' else -1
                if any(sx*(i-x)>=0 and sy*(j-y)>=0 for i,j in sites):
                    continue
                removed={(i,j) for i,j in sites if sx*(i-x)<=0 and sy*(j-y)<=0}
                sites.difference_update(removed)
                sites.add(z)
                if 50352142<t<52330140:
                    changes.append((t,corner,z,removed))
                if t>=52337058:
                    ending.append((t,corner,z,{(i,j,visits[i,j]-int(prior==(i,j))) for i,j in removed}))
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
        if t>=50331648:
            recent[t%16]=z,age%15
        if t==52332729 and (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(
                359,566,1,1033695,1013302):
            raise ValueError('Last loss pose or populations')
        if t==52337059 and (x,y,h)!=(-290,623,3):
            raise ValueError('Final landing')
        prior=z
        visits[z]=age+1
        h=(h+turn[age%len(word)])%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if pending or seen!=[r[5] for r in rows] or len(lost)!=47:
        raise ValueError((seen,pending,len(lost)))
    expected=[(50352143,'SE',(484,223),{(483,223)}),
              (51667423,'NW',(-290,581),set()),(52330092,'SE',(488,294),set())]
    for a,i in enumerate((93,112,113,116,117,136,137),489):
        expected.append((52330000+i,'SE',(a,294),{(a-1,294)}))
    if ending!=[(52337058,'NW',(-289,623),{(-288,623,1),(-289,622,3)}),
                (52337059,'NW',(-290,623),{(-290,581,2),(-289,623,0)})]:
        raise ValueError(('Consecutive pairs',ending))
    if changes!=expected or changes!=gap_table():
        raise ValueError(('Intervening events',changes))
    print('Blank replay through 52,337,059. 31 first losses, 16 companions and 10 intervening changes. Consecutive pairs verified.')


def regenerate():
    fixtures()
    gap_table()
    edits=set()
    for name,src in intervals.generated():
        if (sweep.TARGET/(name+'.lean')).read_bytes()!=src.encode():
            raise ValueError(name)
        edits.add(name)
    for gen,hand,expected in [
            (main, 'Band0 Band1 Band2 Band3 Band4 Band5 Bands Checkpoint Frontiers Northwest Northeast Southwest Southeast',
             (395,383,6313)),
            (sweep, 'Census Chain Check Local Table Core Compare Positions Trail Interval Changes '+
             ' '.join(edits)+' BoundNE BoundSW BoundNW BoundNew BoundOld BoundSE Gap Double '+' '.join('Group'+str(i) for i in range(1,12)),
             (127,123,1980))]:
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
        if len(modules)!=569:
            raise ValueError('Review the set of replay targets')
    # Some frontier checks have multi-gigabyte reductions. Give them
    # separate processes so that memory can be returned between them.
    large = {'Switch48.'+m for m in ('Band0','Northeast','Northwest','Southwest')}
    i=0
    while i<len(modules):
        batch=[modules[i]]
        while (len(batch)<6 and i+len(batch)<len(modules) and
               batch[0] not in large and modules[i+len(batch)] not in large):
            batch.append(modules[i+len(batch)])
        report=run(HERE,'lake','env','leanchecker','--verbose',*batch,
                   stdout=subprocess.PIPE).stdout.splitlines()
        if sorted(report)!=sorted('replaying '+m for m in batch):
            raise ValueError(('Unexpected checker targets',batch,report[:10]))
        i+=len(batch)
        print('Replayed',i,'of',len(modules),'components',flush=True)
    output=run(HERE,'lake','env','lean','ReplaySwitch48.lean',stdout=subprocess.PIPE).stdout
    if output.splitlines()!=['replayed Switch48','replayed Sweep48']:
        raise ValueError(output)
    print(output,end='')


def proofs(fresh=False):
    run(HERE,'lake','build','Switch48','Sweep48')
    groups = {
        'Switch48':'checked checkpoint endpoint each census remaining join_tail candidate histories',
        'Survey48':'nw ne sw se',
        'Step48':'totals translated at48 safe conditional ready complete combined',
        'PanelTest':'verified read_sound Evidence.fresh Evidence.classify Evidence.predict',
        'Loss48':('order totals sharp_of complete_of finish interval complete correct exact_losses read_iff sharp '
                  'endpoint remaining join_tail candidate matching shifts partition survivors same_losses pattern'),
        'Gap48':'trail boundary throughout change_iff exact_changes difference totals interpolate membership sizes newer panel extra doubles consecutive ranks lifetimes exhaust last_two middle_lifetime middle finish endpoint remaining join_tail candidate',
    }
    names=[BASE+a+'.'+b for a,bs in groups.items() for b in bs.split()]
    names.extend(BASE+'Loss48.test'+str(r[5]) for r in fixtures()[1])
    names.extend(BASE+m+'.checked' for m in (*main.NAMES,*sweep.NAMES))
    names.extend('AtlasFrontier.Events.Loss.'+n for n in ['witness','sound'])
    names.extend('TurmiteInterop.Itinerary.Corner.'+n for n in
                 'Extreme.unique_order Flank.corners Flank.outside Flank.clear Flank.losses'.split())
    names.extend('TurmiteInterop.Itinerary.Corner.Boundary.'+n
                 for n in 'exact_iff between add step interval'.split())
    names.append('TurmiteInterop.Itinerary.Corner.Extreme.lifetime_iff')
    check_axioms(HERE,['Sweep48'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Sweep48')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical',action='store_true',help='also simulate from blank in Python')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay',action='store_true',help='replay all 571 new modules against imports')
    mode.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args=parser.parse_args()
    regenerate()
    if args.numerical:
        independent()
    proofs(args.fresh)
    if args.replay:
        replay()
