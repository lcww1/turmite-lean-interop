"""Check the 2^24 prefix, the exact lifetime and the conditional local comparison."""
import argparse
import re
from collections import Counter
import generate_switch16 as gen
from verify_frontier import HERE,run,check_axioms
from verify_switch_guard import extremes

BASE = 'AtlasFrontier.SwitchGuard.'
DIR = gen.g.DIR
HAND = {'Column','Frontiers','Northwest','Northeast','Southeast','Southwest','Checkpoint','Twins','Clear','Lifetime'}


def fixtures():
    """Read just the literal lists checked by the Lean theorems."""
    data = (gen.TARGET/'Twins.lean').read_text()
    rows = []
    for name,n in [('early',30),('pre',3),('post',27)]:
        source = data.split('def '+name+' : List Reading :=')[1].split('\n\n')[0]
        values = [(int(x),int(y),DIR.index(h),int(d)) for x,y,h,d in
                  re.findall(r'\(\((-?\d+),(-?\d+)\),\.(\w+),(\d+)\)',source)]
        if len(values)!=n:
            raise ValueError(name)
        rows.append(values)
    front = {}
    data = (gen.TARGET/'Frontiers.lean').read_text()
    for name in ('southwest','northwest','southeast','northeast'):
        source = data.split('def '+name+' : Marks :=')[1].split(']')[0]
        front[name] = [tuple(map(int,a)) for a in re.findall(r'\(\((-?\d+),(-?\d+)\),(\d+)\)',source)]
    if Counter(n for arr in front.values() for x,y,n in arr)!={2:1,3:21}:
        raise ValueError(front)
    return rows[0],rows[1]+rows[2],front


def losses(front):
    """Exact loss schedule as certified by Sweep.correct and Sweep.complete."""
    raw=(HERE/'Sweep22.lean').read_text().split('def rows : List Row :=')[1].split('theorem order')[0]
    rows=[]
    for sx,sy,x,y,k,t in re.findall(
            r'⟨(true|false),(true|false),\((-?\d+),(-?\d+)\),(\d+),(\d+)⟩',raw):
        name=('north' if sy=='true' else 'south')+('east' if sx=='true' else 'west')
        rows.append((name,int(x),int(y),int(k),int(t)))
    if (len(rows)!=22 or any(a[-1]>=b[-1] for a,b in zip(rows,rows[1:])) or
            sorted(i[:-1] for i in rows)!=sorted((d,*p) for d in front for p in front[d])):
        raise ValueError(rows)
    return rows


def occurrences(xs,ys):
    """Count overlapping matches."""
    i=n=0
    while (j:=xs.find(ys,i))!=-1:
        i=j+1
        n+=1
    return n


def independent():
    """Unpacked simulation with unreduced counts and no checkpoint inputs."""
    early,late,front = fixtures()
    pattern = bytes(h+4*d for x,y,h,d in late[6:20])
    # The 27 moves between 28 successive positions fix their path up to translation.
    route = bytes(h for x,y,h,d in late[2:29])
    readings,heads = bytearray(),bytearray()
    word = 'LLLRLLRRLLLLRRR'
    times = {**dict(enumerate(early,16329015)),**dict(enumerate(late,62357117))}
    visits = {}
    hits = []
    loss = None
    pending=losses(front)
    previous=None
    turn = [1 if v=='R' else -1 for v in word]
    x=y=h=0
    expected={gen.STOP:(5,9,3),62357192:(19,32,16)}
    for t in range(62357193):
        z=x,y
        age=visits.get(z,0)
        digit=age%15
        if t<=26:
            nw = (z==(0,1) or (0,1) in visits) and all(
                u>0 or v<1 or (u,v)==(0,1) for u,v in [*visits,z])
            if nw!=(15<=t<26) or (t==24 and visits.get((0,1))!=3):
                raise ValueError(('Early northwest loss',t,z))
            if 24<=t<=26 and z!=[(0,0),(-1,0),(-1,1)][t-24]:
                raise ValueError(('Unexpected turn',t,z))
        if t in times and times[t]!=(x,y,h,digit):
            raise ValueError((t,z,h,digit))
        if z==(376,341) and t<=17276236:
            hits.append(t)
        if t>=gen.STOP and not loss and x>=376 and y<=341:
            loss=t,z
        if pending and gen.STOP<t<=17276158:
            for entry in pending[:]:
                name,u,v,k,clock=entry
                if z==(u,v):
                    if t+1!=clock or k!=3 or age!=3:
                        raise ValueError(('Earlier visit',entry,t,z,age))
                    continue
                if ((x>=u if name.endswith('east') else x<=u) and
                        (y>=v if name.startswith('north') else y<=v)):
                    if clock!=t or ((previous==(u,v))!=(k==3)):
                        raise ValueError(('First loss',entry,t,z,previous))
                    pending.remove(entry)
        if t==gen.STOP:
            if (x,y,h,len(visits),sum(v%15!=0 for v in visits.values()))!=(-140,120,2,610443,602930):
                raise ValueError('Wrong endpoint')
            for visible in [True,False]:
                found = extremes(visits,z,visible)
                if [[(u,v,visits.get((u,v),0)) for u,v in f] for f in found]!=list(front.values()):
                    raise ValueError(found)
        readings.append(h+4*digit)
        heads.append(h)
        if t in (gen.STOP,62357192):
            # The route may start at time zero. Both patterns must fit in [0,t].
            i=n=0
            while (j:=readings.find(pattern,i))!=-1:
                if j>=5 and heads[j-4:j+23]==route:
                    n+=1
                i=j+1
            actual = (occurrences(heads[1:],route),occurrences(readings,pattern),n)
            if actual != expected[t]:
                raise ValueError((t,actual))
            print('Numerical through',t,'route / readings / both',*actual,flush=True)
        if gen.STOP<=t<=17276158:
            previous=z
        visits[z]=age+1
        h=(h+turn[digit])%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if pending:
        raise ValueError(pending)
    if hits!=[16329027,16329031,17276103,17276235] or loss!=(17276019,(376,331)):
        raise ValueError((hits,loss))
    print('Numerical comparison passed for 22 marks, both traces, all 22 first losses and four visits.')


def regenerate():
    seen=set()
    tally = Counter()
    for name,source in gen.generated():
        if name in seen or (gen.TARGET/(name+'.lean')).read_bytes()!=source.encode():
            raise ValueError('Mismatch '+name)
        seen.add(name)
        tally['intervals']+=source.count('theorem part')+source.count('def mid10223104')
        tally['blocks']+=name.startswith('Block')
        tally['bytes']+=len(source.encode())
        if name in (*gen.NAMES,'Coda'):
            print(name,len(seen),dict(tally),flush=True)
    if (len(seen)!=561 or tally['blocks']!=543 or tally['intervals']!=9583 or
            seen|HAND!={p.stem for p in gen.TARGET.glob('*.lean')}):
        raise ValueError('Module list changed')
    losses(fixtures()[2])


def proofs(fresh=False):
    run(HERE,'lake','build','Sweep22')
    groups = {
        'Switch16':'nextSeven at15 checked checkpoint each census exception saturated lifetime four loss early comparison remaining shorter join_tail histories candidate east west_iff sharp',
        'Landing':'first_three adjacent from_cut west_iff',
        'Boundary':'se ne nw sw',
        'Advance':'totals prefix16 guard conditional ready complete combined exception',
        'Twins':'earlier later sample first second comparison marks',
        'Coda':'two_only returns turns reaches open_region prior four lifetime',
    }
    names = [BASE+a+'.'+b for a,bs in groups.items() for b in bs.split()]
    names += [BASE+n+'.checked' for n in (*gen.NAMES,'Coda')]
    names += ['TurmiteInterop.Itinerary.Corner.'+n for n in
              'FirstChange.local_count FirstChange.column FirstChange.exact Marks.correct Marks.history'.split()]
    names.extend('AtlasFrontier.Sweep22.'+n for n in ('sound','pinned','Opening.seven','Opening.initial','Opening.remote_loss'))
    names.extend(BASE+'Sweep.'+n for n in ('earlier','order','complete','correct','gone','sharp'))
    names.extend(BASE+'Sweep.probe'+str(t-1) for _,_,_,k,t in losses(fixtures()[2]) if k==3)
    check_axioms(HERE,['Sweep22'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Sweep22')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical',action='store_true',help='also simulate the full trajectory')
    parser.add_argument('--fresh',action='store_true',help='also replay the entire import closure')
    args=parser.parse_args()
    regenerate()
    if args.numerical:
        independent()
    proofs(args.fresh)
