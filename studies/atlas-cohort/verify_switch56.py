"""Check the checkpoint losses, blank entrance and interruption theorem."""
import argparse
import csv
import re
import subprocess
from collections import Counter
import generate_switch56 as main
import generate_sweep56 as sweep
import generate_switch_join as link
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
    rows=[(*r[:-1],'remote' if r[5]==58732216 else r[-1]) for r in rows]
    if (len(rows)!=32 or any(r[4]!=3 or r[1:3]!=r[6:8] for r in rows if r[-1]!='remote') or
            Counter(r[-1] for r in rows)!={0:16,6:11,14:4,'remote':1} or
            sorted(r[:4] for r in rows)!=sorted((c,*z) for c in front for z in front[c])):
        raise ValueError('Different lists')
    with (HERE/'losses56.csv').open() as f:
        saved=list(csv.reader(f))
    if (saved[0]!='corner x y count prior loss from_x from_y to_x to_y witness'.split() or
            saved[1:]!=[list(map(str,r)) for r in rows]):
        raise ValueError('CSV and Lean records differ')
    return front,rows


def trace():
    s=(sweep.TARGET/'Trace.lean').read_text().split('def samples :')[1].split('def atIndex')[0]
    samples=[(int(x),int(y),d,int(k)) for x,y,d,k in
             re.findall(r'\(\((-?\d+),(-?\d+)\),\.(\w+),(\d+)\)',s)]
    a=(sweep.TARGET/'Row.lean').read_text().split('def times : List Nat := [')[1].split(']')[0]
    times=list(map(int,a.split(',')))
    if len(samples)!=92 or times!=[1,2,5,6,25,26,29,30,49,50,53,54,73,74,77]:
        raise ValueError('Wrong trace or times')
    with (HERE/'trace56.csv').open() as f:
        saved=list(csv.reader(f))
    if saved!=['time x y heading read'.split()]+[
            list(map(str,[58732212+i,*rec])) for i,rec in enumerate(samples)]:
        raise ValueError('CSV and Lean trace differ')
    return samples,times


T = 62357192


def contacts():
    """The twelve intervals from the original local certificates."""
    src=(HERE/'Opposite/SwitchCorners.lean').read_text().split('theorem coverage')[0]
    data=[tuple(map(int,r)) for r in re.findall(r'⟨(\d+),(\d+),(\d+),\((\d+),(\d+)\),(\d+)⟩',src)]
    with (HERE/'contacts56.csv').open() as f:
        saved=list(csv.reader(f))
    if len(data)!=12 or saved!=['multiple start stop x y symbol'.split()]+[list(map(str,r)) for r in data]:
        raise ValueError('CSV and contact certificates differ')
    return data


def windows(readings,board):
    """A finite check of the first translated box comparison, at each
    of 358 successive clocks and for the first seven multiples."""
    ends={}
    for m,a,b,x,y,n in contacts():
        for i in range(a,b):
            if (m,i) in ends:
                raise ValueError('Overlapping rows')
            ends[m,i]=(x,y,n)
    def shifted(t):
        x,y,h,n=readings[t]
        return (x+2,y-2,h,n)
    if (readings[122][:2]==shifted(-2)[:2] or readings[123][:2]!=shifted(-1)[:2] or
            readings[123][2]==shifted(-1)[2] or
            any(readings[i+124]!=shifted(i) for i in range(1102))):
        raise ValueError('Translation boundary')
    snapshots=[]
    for i in range(1226):
        snapshots.append(dict(board))
        x,y,_,n=readings[i]
        if board[x,y]!=n:
            raise ValueError(('Local field',i))
        board[x,y]=(n+1)%15
    gaps={}
    for m in range(1,8):
        q=124*m
        passed=False
        for i in range(358):
            xs,ys,_,_=zip(*(readings[j] for j in range(i,i+q)))
            west,east,south,north=min(xs),max(xs),min(ys),max(ys)
            a,b=snapshots[i],snapshots[i+q]
            bad={(x,y) for x in range(west,east+1) for y in range(south,north+1)
                 if a[x,y]!=b[x+2*m,y-2*m]}
            expected=(i>=122 or m==1 and i<8) and (m<=3 or m==4 and i<273 or m==5 and i<149 or i>=357)
            if bool(bad)==expected:
                raise ValueError(('Tight box',m,i,bad))
            if not bad:
                passed=True
            elif passed:
                z=(east,north) if m==1 else (west,south)
                far=(west,south) if m==1 else (east,north)
                if z not in bad or far in bad or not a[z] or b[z[0]+2*m,z[1]-2*m]:
                    raise ValueError(('Wrong corner',m,i,z))
                gaps[m,i]=(*z,a[z])
    if gaps!=ends or len(gaps)!=406 or len({i for m,i in gaps})!=322:
        raise ValueError('Incorrect interruption counts or contacts')
    for i in range(273,357):
        x,y,n=gaps[4,i]
        a,b,k=gaps[5,i]
        if (x,y-2)!=(a,b) or n==k:
            raise ValueError(('Double failure',i))
    print('2,506 tight box comparisons. 406 interrupted pairs, 322 clocks, 84 overlaps.')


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
    samples,times=trace()
    pending={(r[1],r[2]):r for r in rows}
    seen=[]
    lost=set()
    readings={}
    for t in range(T+1226):
        z=x,y
        age=visits.get(z,0)
        if t==61587456 and (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(
                -44,-510,0,1173113,1151328):
            raise ValueError('Handoff pose or populations')
        if t>=T-2:
            readings[t-T]=(x,y,h,age%15)
        if t==T:
            if (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(538,302,2,1268929,1247019):
                raise ValueError('Entrance pose or populations')
            board={(a,b):visits.get((a,b),0)%15 for a in range(535,580) for b in range(255,305)}
        if t==57355281 and (z,age)!=((-309,602),0):
            raise ValueError('First arrival')
        if 58732212<=t<=58732303 and (x,y,('north','east','south','west')[h],age%15)!=samples[t-58732212]:
            raise ValueError(('Trace mismatch',t))
        if t==58720256:
            if (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(36,452,0,1118837,1097400):
                raise ValueError('Checkpoint pose or populations')
            for visible in (False,True):
                for c,marks in zip(ORDERS,extremes(visits,z,visible)):
                    if [(a,b,visits.get((a,b),0)) for a,b in marks]!=front[c]:
                        raise ValueError((c,visible,marks))
            active={c:{(a,b) for a,b,_ in front[c]} for c in ORDERS}
        if 58720256<t<=58750130 and not age:
            for corner,sites in active.items():
                sx=1 if corner[1]=='E' else -1
                sy=1 if corner[0]=='N' else -1
                if any(sx*(i-x)>=0 and sy*(j-y)>=0 for i,j in sites):
                    continue
                removed={(i,j) for i,j in sites if sx*(i-x)<=0 and sy*(j-y)<=0}
                sites.difference_update(removed)
                sites.add(z)
                if 58732215<t<=58732292:
                    changes.append((t,corner,z,removed))
            for site,r in list(pending.items()):
                c,a,b,_,k,loss,u,v,p,q,lag=r
                if z==site or (x<a if c[1]=='E' else x>a) or (y<b if c[0]=='N' else y>b):
                    continue
                if (t,prior,z,visits[site],age)!=(loss,(u,v),(p,q),k+int(site==prior),0):
                    raise ValueError((t,prior,z,r))
                if lag=='remote':
                    if site!=(-309,602) or k!=1 or prior==site:
                        raise ValueError('Expected a remote loss')
                    lost.add(site)
                    seen.append(loss)
                    del pending[site]
                    continue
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
        if t>=58720256:
            recent[t%16]=z,age%15
        if t==58750130 and (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(
                505,201,2,1123149,1101707):
            raise ValueError('Last loss pose or populations')
        prior=z
        visits[z]=age+1
        h=(h+turn[age%len(word)])%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if pending or seen!=[r[5] for r in rows] or len(lost)!=48:
        raise ValueError((seen,pending,len(lost)))
    expected=[]
    for j,i in enumerate(times):
        removed={(-309-j,602)}
        if i==77:
            removed.add((-324,601))
        expected.append((58732215+i,'NW',(-310-j,602),removed))
    if changes!=expected:
        raise ValueError(('Intervening events',changes))
    for i,((a,b,d,k),(x,y,e,l)) in enumerate(zip(samples,samples[24:])):
        p=(a-4,b)==(x,y)
        f=p and e==d
        if (p,f,f and l==k)!=(1<=i<=66,2<=i<=66,2<=i<=66 and i not in (58,62,66)):
            raise ValueError(('24-step translation',i))
    windows(readings,board)
    print('Blank replay to the entrance at 62,357,192. 32 first losses, 16 companions, 92 samples and 15 row changes.')


def regenerate():
    fixtures()
    trace()
    contacts()
    for gen,hand,expected in [
            (main, 'Band0 Band1 Band2 Band3 Band4 Band5 Bands Checkpoint Frontiers Northwest Northeast Southwest Southeast',
             (404,390,6531)),
            (sweep, 'Census Chain Table Core Birth Early Changes Copies Row Trace Translation '+
             ' '.join('Group'+str(i) for i in range(1,12)), (4,2,54)),
            (link, 'Entry Law Overlap Counts', (180,174,2884))]:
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
    explicitly and invoke the same replay function on the three roots.
    """
    if modules is None:
        modules = sorted(f'{root.name}.{f.stem}' for root in (main.TARGET,sweep.TARGET,link.TARGET)
                         for f in root.glob('*.lean'))
        if len(modules)!=627:
            raise ValueError('Review the set of replay targets')
    # Some frontier checks have multi-gigabyte reductions. Give them
    # separate processes so that memory can be returned between them.
    large = {'Switch56.'+m for m in ('Band0','Northeast','Northwest','Southwest')}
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
    output=run(HERE,'lake','env','lean','ReplaySwitch56.lean',stdout=subprocess.PIPE).stdout
    if output.splitlines()!=['replayed Switch56','replayed Sweep56','replayed SwitchJoin']:
        raise ValueError(output)
    print(output,end='')


def proofs(fresh=False):
    run(HERE,'lake','build','Switch56','Sweep56','SwitchJoin')
    groups = {
        'Switch56':'checked checkpoint endpoint each census remaining join_tail candidate histories',
        'Survey56':'nw ne sw se',
        'Step56':'totals translated at56 safe conditional ready complete combined',
        'Loss56':('order totals sharp_of complete_of finish interval complete correct exact_losses read_iff sharp '
                  'endpoint remaining join_tail candidate starts away history'),
        'Row56':('checked read steps step_spec bounds reached region front other changes change_iff windows '
                 'copies same_trace different_losses one_departure lifetime_one visit lifetime initial trace '
                 'northwest unchanged every_step when_changed lag24 observations losses'),
    }
    groups['SwitchRecord']=('alternative prior walk observations previous_cell boundary classified runs result '
                            'interrupted side overlap parallel enumerate totals distinct')
    groups['Joined']=('final_run middle hit histories entry primitive classified clocks schedule any_rectangle '
                      'all_multiples interruptions which_corner lags_at simultaneous marks no_fixed_corner')
    names=[BASE+a+'.'+b for a,bs in groups.items() for b in bs.split()]
    names.extend(BASE+'Loss56.test'+str(r[5]) for r in fixtures()[1])
    names.extend(BASE+m+'.checked' for m in (*main.NAMES,*sweep.NAMES,*link.NAMES))
    names.extend('TurmiteInterop.Itinerary.Corner.Extreme.'+n for n in
                 'unique_order unique_remote covered_iff row_iff'.split())
    check_axioms(HERE,['SwitchJoin'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','SwitchJoin')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical',action='store_true',help='also simulate from blank in Python')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay',action='store_true',help='replay all 630 new modules against imports')
    mode.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args=parser.parse_args()
    regenerate()
    if args.numerical:
        independent()
    proofs(args.fresh)
    if args.replay:
        replay()
