"""Reconstruct the two ends of the guarded switch. The middle is conditional."""
import argparse
from collections import Counter
import subprocess
import tempfile
from time import monotonic
from pathlib import Path

import generate_switch_guard as g
from verify_frontier import HERE, run, check_axioms


def extremes(visits,head,visible):
    """Compute all four Pareto frontiers, including the two endpoints."""
    columns = {}
    def add(x,y):
        if x not in columns:
            columns[x] = [y,y]
        else:
            c = columns[x]
            if y<c[0]:
                c[0]=y
            if y>c[1]:
                c[1]=y
    for (x,y),n in visits.items():
        if not visible or n%len(g.WORD):
            add(x,y)
    add(0,0)
    add(*head)
    def frontier(k,east):
        best = None
        for x in sorted(columns,reverse=east):
            y = columns[x][k]
            if best is None or (y>best if k else y<best):
                best = y
                yield (x,y)
    return [list(frontier(i,e)) for e in [False,True] for i in (0,1)]


def independent():
    """Count every departure from blank. Include cells with zero final phase."""
    pose,packed = g.propose()
    late,keys = g.late()
    if len(keys)!=1090 or len(late[g.CUT][1])!=676:
        raise ValueError('Unexpected projected state')
    x=y=h=0
    first = None
    visits = {}
    marks = []
    at = {}
    for t in range(g.STOP+72):
        if t in (g.EARLY*4,g.EARLY*8,g.CUT,g.STOP):
            at[t] = (x,y,h,len(visits),sum(v%len(g.WORD)!=0 for v in visits.values()))
            boundary = extremes(visits,(x,y),False)
            if boundary!=extremes(visits,(x,y),True):
                raise ValueError(('Extremal sites differ',t))
            print('Frontier sizes SW NW SE NE at',t,*map(len,boundary))
            if t==g.CUT:
                board = {}
                for (a,b),v in visits.items():
                    if v%len(g.WORD):
                        g.insert(board,a,b,v%len(g.WORD))
                if (x,y,h)!=pose or board!=packed:
                    raise ValueError('Independent cut differs')
        v = visits.get((x,y),0)
        if x>=543 and first is None:
            first = t,x,y
        # The western half-column must be clear up to the cut. Only its
        # top cell is excluded on the approach. Check unreduced counts.
        if x>=542 and y<=302 and (x>=543 or y==302 or t<g.CUT):
            marks.append((t-g.STOP,x,y,v))
        visits[x,y] = v+1
        h = (h+(1 if g.WORD[v%len(g.WORD)]=='R' else -1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    expected = [(8,542,302,0),(9,543,302,0),(12,542,302,1),(13,543,302,1)]
    if (first!=(61595957,543,350) or marks!=expected or
        at[g.STOP][:3]!=(542,306,2) or (x,y,h)!=(538,302,2)):
        raise ValueError((at,first,marks,x,y,h))
    print('Numerical only. Clock, x, y, heading, distinct departures, nonzero phases')
    for t,a in at.items():
        print(t,*a)
    print('First x >= 543',first,'departures (offset, x, y, earlier visits)',marks)


def literal_counts():
    """Count nonempty trie nodes in a source with sharing removed.

    Each atT is counted once. Inline the dN references transitively,
    including shared descendants. Empty leaves are not counted.
    """
    import re
    counts = Counter()
    sizes = {}
    for name in ('Opening','Second','Third','Fourth','Fifth','Sixth','Seventh','Eighth','Approach'):
        files = [name+'Data']+re.findall(r'import SwitchGuard\.(Block[0-9]+)',
                                       (g.TARGET/(name+'.lean')).read_text())
        for part in files:
            for line in (g.TARGET/(part+'.lean')).read_text().splitlines():
                if not line.startswith(('def d','def at')):
                    continue
                _,symbol,expr = line.split(' ',2)
                nodes = expr.count('.node ')
                size = nodes+sum(sizes[name,d] for d in re.findall(r'\bd[0-9]+\b',expr))
                if symbol.startswith('d'):
                    sizes[name,symbol] = size
                else:
                    counts['unfolded']+=size
                    counts['snapshots']+=1
                counts['stored']+=nodes
                counts['writes']+=line.count('.write ')
    return counts


def regenerate():
    counts = Counter()
    seen = set()
    for name,source in g.generated():
        if (name in seen or (g.TARGET/(name+'.lean')).read_bytes()!=source.encode()):
            raise ValueError('Changed source '+name)
        seen.add(name)
        if name not in ('Repacked','Candidate'):
            counts['bytes']+=len(source.encode())
            counts['nodes']+=source.count('.node ')
            counts['blocks']+=name.startswith('Block')
            counts['intervals']+=source.count('theorem part')+source.count('theorem refine')
            counts['intervals']-=source.count('theorem refine')//4
            counts['shared']+=source.count(' : Board :=')
    if (seen|{'Base','Narrow','Handoff','Reframe','Sector','NoWest','Landing'}!={p.stem for p in g.TARGET.glob('*.lean')}
        or counts['blocks']!=559):
        raise ValueError(('Unexpected generated files',counts))
    literal = literal_counts()
    if literal['stored']!=counts['nodes'] or literal['snapshots']!=counts['intervals']+9:
        raise ValueError(('Node count',literal,counts))
    print(literal)
    print('Generated modules',len(seen),counts)
    return counts


def proofs(fresh):
    run(HERE,'lake','build','SwitchGuard')
    names = ['AtlasFrontier.SwitchGuard.'+s for s in
        ('count coverage matches_at enter within address number added compatible narrow '
         'Candidate.accepts Candidate.pose_matters Candidate.used Candidate.unused '
         'southeast mixed clean_iff count_corner covers clean endpoint full_cut last72 projections reject '
         'equal_tiles repacked opening extension extended suffix at_cut state_only thin_bridge entrance '
         'by_frame by_candidate switches east_history floor_of_body both_histories '
         'Landing.closed Landing.column Landing.local_trace Landing.forget Landing.prior '
         'Landing.away Landing.earlier Landing.matched Landing.approach Landing.frozen '
         'Landing.east_only Landing.sector_only Landing.west_only Landing.corners').split()]
    names.extend('TurmiteInterop.GuardedReplay.'+s for s in
        ('Guarded.append of_frame Guarded.weaken Guarded.from_blank Guarded.untouched '
         'Guarded.blank_off untouched sound certify Agree.step Agree.walk Guarded.transfer agree_tiles').split())
    names.extend('TurmiteInterop.Itinerary.Corner.'+s for s in
                 ('axis_at','forced','Closed.untouched','Closed.hit_iff'))
    check_axioms(HERE,['SwitchGuard'],names)
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','SwitchGuard')


def benchmark():
    """Time two 1,024-move proofs on identical inputs. Exclude data elaboration."""
    from generate_sparse import trie
    import resource
    run(HERE,'lake','build','SwitchGuard.Base')
    late,keys = g.late()
    for start,guard,pose,board in ((0,'permit',(0,0,0),{}),(g.CUT,'useTiles',*late[g.CUT])):
        sample,_ = g.record(start,start+2048,pose,board.copy())
        body = [f'def mask : Nat := {sum(1<<k for k in keys):#x}',
                'def useTiles (z : Cell) := permit z && mask.testBit (tile grid z)']
        for j in range(3):
            (x,y,h),b = sample[start+1024*j]
            body.append(f'def a{j} : Snapshot := ⟨({x},{y}),.{g.DIR[h]},{trie(b)}⟩')
        with tempfile.TemporaryDirectory() as d:
            import os
            env = os.environ.copy()
            env['LEAN_PATH'] = d+os.pathsep+subprocess.check_output(
                ['lake','env','printenv','LEAN_PATH'],cwd=HERE,text=True).strip()
            env['LEAN_NUM_THREADS']='1'
            path = Path(d)/'Inputs.lean'
            path.write_text(g.module('Bench',['Base'],'\n'.join(body)))
            subprocess.run(['lean','-o','Inputs.olean',path.name],cwd=d,env=env,check=True)
            for label,proof in [('conversion','checked rfl'),('guard','GuardedReplay.certify (by decide +kernel)'),
                                ('plain','MovingReplay.certify (by decide +kernel)')]:
                goal = 'Segment' if label=='plain' else 'Guarded '+guard
                code = g.module('Bench',['Base'],'\n'.join(
                    f'theorem s{i} : {goal} grid word a{i} a{i+1} 1024 := {proof}' for i in range(2)))
                path = Path(d)/'Measure.lean'
                path.write_text(code.replace('import SwitchGuard.Base','import Inputs'))
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                begin = monotonic()
                subprocess.run(['lean',path.name],cwd=d,env=env,check=True)
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                print(start,label,'seconds elapsed/user/system',
                      *(round(t,2) for t in (monotonic()-begin,after.ru_utime-before.ru_utime,
                                            after.ru_stime-before.ru_stime)))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument('--numerical',action='store_true')
    parser.add_argument('--benchmark',action='store_true',help='only run the two small benchmarks')
    args = parser.parse_args()
    if args.benchmark:
        benchmark()
    else:
        regenerate()
        if args.numerical:
            independent()
        proofs(args.fresh)
