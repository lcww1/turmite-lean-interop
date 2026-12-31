"""Check the milestone, every loss and the explicit open handoff."""
import argparse
import csv
import re
from collections import Counter
import generate_switch24 as main
import generate_sweep27 as sweep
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
        rows.append((key,x,y,k,t,a,b,u,v))
    if [r[4] for r in rows] != list(map(int,re.findall(r'r(\d+)',table.split('def rows :')[1]))):
        raise ValueError('Lean row order')
    if (len(rows)!=27 or Counter(r[3] for r in rows)!={1:1,2:1,3:25} or
            sorted(r[:4] for r in rows)!=sorted((c,*z) for c in front for z in front[c])):
        raise ValueError('Frontier coverage')
    with (HERE/'losses27.csv').open() as f:
        saved=list(csv.reader(f))
    if (saved[0]!='corner x y count loss from_x from_y to_x to_y'.split() or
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
    hits={(443,394):[],(-246,521):[],(446,395):[]}
    pending={(r[1],r[2]):r for r in rows}
    seen=[]
    for t in range(29136121):
        z=x,y
        age=visits.get(z,0)
        if z in hits:
            hits[z].append(t)
        if t==25165824:
            if (x,y,h,len(visits),sum(n%15!=0 for n in visits.values()))!=(-94,78,0,803567,791834):
                raise ValueError('Checkpoint pose or populations')
            for visible in (False,True):
                for c,marks in zip(ORDERS,extremes(visits,z,visible)):
                    if [(a,b,visits.get((a,b),0)) for a,b in marks]!=front[c]:
                        raise ValueError((c,visible,marks))
        # The union of the 27 dominating quadrants misses this open rectangle.
        if t>25165824 and not (-417<x<420 and -101<y<194):
            for site,r in list(pending.items()):
                c,a,b,k,loss,u,v,p,q=r
                if z==site or (x<a if c[1]=='E' else x>a) or (y<b if c[0]=='N' else y>b):
                    continue
                if ((t,prior,z,visits[site])!=(loss,(u,v),(p,q),k+(prior==site)) or
                        (prior!=site and ((a==x)+(b==y)!=1 or (a==x)!=(t%2==1)))):
                    raise ValueError((t,prior,z,r))
                seen.append(loss)
                del pending[site]
        prior=z
        visits[z]=age+1
        h=(h+turn[age%len(word)])%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if (pending or seen!=[r[4] for r in rows] or hits[443,394][:3]!=[24792481,24792485,26110849]
            or hits[-246,521]!=[24797647] or hits[446,395]!=[24792491,24792495,24792499,29136043]):
        raise ValueError((seen,hits))
    print('Trajectory agrees through 29,136,120, including all 27 first losses and three histories.')


def regenerate():
    fixtures()
    for gen,hand,expected in [
            (main, 'Bands Checkpoint Entries Frontiers Northwest Northeast Southwest Southeast',
             (498,482,8275)),
            (sweep, 'AllOrders Avoid Census Chain Check Distant Table '+' '.join('Group'+str(i) for i in range(1,10)),
             (254,244,3978))]:
        seen=set()
        parts=blocks=0
        for name,source in gen.generated():
            if name in seen or (gen.TARGET/(name+'.lean')).read_bytes()!=source.encode():
                raise ValueError('Mismatch '+name)
            seen.add(name)
            parts+=source.count('theorem part')+source.count('theorem refine')-int(name=='Block18890752')
            blocks+=name.startswith('Block')
        if ((len(seen),blocks,parts)!=expected or
                seen|set(hand.split())!={p.stem for p in gen.TARGET.glob('*.lean')}):
            raise ValueError((gen.TARGET,len(seen),blocks,parts))
        print(gen.TARGET.name,'matched',len(seen),'modules and',parts,'intervals',flush=True)


def proofs(fresh=False):
    run(HERE,'lake','build','Switch24','Sweep27')
    groups = {
        'Switch24':'nextSeven checked previous checkpoint endpoint each census remaining join_tail candidate histories',
        'Distant':'three one two pair fresh all_orders update',
        'Survey24':'nw ne sw se',
        'Step24':'totals translated at24 safe conditional ready complete combined exhaust previous',
        'Losses':('order complete_of sharp_of stay interval finish avoid avoidTwo landingTwo landingThree '
                  'complete correct sharp remote other remaining join_tail candidate')
    }
    names=[BASE+a+'.'+b for a,bs in groups.items() for b in bs.split()]
    names.extend(BASE+'Losses.test'+str(r[4]) for r in fixtures()[1])
    names.extend(BASE+m+'.checked' for m in (*main.NAMES,*(r[0] for r in sweep.STAGES)))
    names.extend('AtlasFrontier.Events.Loss.'+n for n in ['witness','sound'])
    names.extend('TurmiteInterop.Itinerary.Corner.'+n for n in
                 ('Extreme.loss_iff Extreme.away_iff Extreme.here_iff FirstChange.return_iff '
                  'axis_clock Extreme.parity Extreme.unique_remote Extreme.all_losses Extreme.replacement Extreme.old_or_new Extreme.only_entry Extreme.unchanged Extreme.uncovered Extreme.only_order Extreme.unique_order two_losses').split())
    check_axioms(HERE,['Sweep27'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Sweep27')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical',action='store_true',help='also simulate from blank in Python')
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args=parser.parse_args()
    regenerate()
    if args.numerical:
        independent()
    proofs(args.fresh)
