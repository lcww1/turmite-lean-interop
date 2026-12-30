"""Independent checks of the southwest highway and its three interruptions."""
import argparse
import csv
from pathlib import Path

from generate_profiles import run as replay, hull
from verify_frontier import HERE, run, check_axioms
from verify_gap_blank import numerical
from verify_gaps import decider
from verify_marked196 import expand, previous, exports

WORD, T, P = 'LLRRRLRLRRLLLR', 101300, 726


def archived(sched, checkout):
    tests, count = [], 0
    for m in range(1,9):
        spans = sched[m]
        starts = {u+j for a,b in spans for u in (a,b) for j in (-1,0)}
        for a,b in spans[1:]:
            starts.update(range(a,b))
        trials = [(T+i, i>=0 and not any(a<=i<b for a,b in spans)) for i in sorted(starts)]
        tests.append(f'test({WORD!r},{P*m},({-5*m},{-5*m}),{trials!r},(1,-1))')
        count += 2*len(trials)
    earlier = [(256241+i, not (77<=i<229 or 461<=i<613))
               for a,b in ((77,229),(461,613)) for i in range(a-1,b+1)]
    tests.append(f"test('LLRL',384,(4,4),{earlier!r},(1,-1))")
    count += 2*len(earlier)
    decider(checkout, '\n'.join(tests))
    print(count, 'archived checker comparisons including reflections')


def physical():
    path, board, _, _, _ = replay(WORD,T,P)
    marks = sorted((x,y,c) for (x,y),c in board.items()
                   if x <= -36 and y <= 3 and x-y > -31 and c)
    if len(marks) != 124 or max(x-y for x,y in path) != -31:
        raise ValueError('Changed quadrant')
    return 'x,y,phase\n'+''.join(f'{x},{y},{c}\n' for x,y,c in marks)


def independent(sched, checkout):
    previous(WORD, sched)
    numerical((WORD,T,P,-5,-5,sched), set(sched))
    if physical() != (HERE/'gap726-cells.csv').read_text():
        raise ValueError('Numerical overlay differs')
    with (HERE/'gap726-contacts.csv').open() as src:
        rows = [tuple(map(int,r)) for r in list(csv.reader(src))[1:]]
    # Fresh literal departures and all idle marks, including those omitted
    # by compression. Scan copies until even the east edge lies west of
    # every possible mark. No period extrapolation or fitted transforms.
    path, board, *_ = replay(WORD,T,7*P)
    marks = {(x,y):c for (x,y),c in board.items() if x-y > -31 and c}
    west = min(x for x,y in marks)
    corners, count = [], 0
    for m in (1,2,3):
        (_,first),(loss,back) = sched[m]
        end = loss
        for i in range(first,2166):
            a,b,w,h = hull(path[i:i+P*m])
            x = a+w-1
            found = set()
            for j in range((x-west)//(5*m)+1):
                t = 5*m*j
                found.update((j,u,v) for u,v in marks if
                             a-t<=u<=x-t and b-t<=v<b+h-t)
            if loss <= i < back:
                if i==loss:
                    top = b
                if found != {(0,x,y) for y in range(b,top+1)}:
                    raise ValueError(('Column mismatch',m,i,found))
                count += len(found)
                corners.append((m,i,x,b,marks[x,b]))
                end = i+1
            elif found:
                raise ValueError(('Unexpected blocker',m,i,found))
        if end!=back:
            raise ValueError('Truncated interruption')
    if (len(corners),count)!=(1362,4184) or corners != [
            (m,i,x,y,c) for m,a,b,x,y,c in rows for i in range(a,b)]:
        raise ValueError(('Changed contacts',len(corners),count))
    print(len(corners),'interrupted starts and',count,'cell occurrences, all in copy zero')
    # Same physical cell in two different copies, one cycle apart.
    path, board, *_ = replay('LLRL',256241,3*384)
    idle = [(x,y) for (x,y),c in board.items() if c and x-y > -91]
    if board[-33,54]!=2 or board.get((-37,50),0)!=0:
        raise ValueError('Changed LLRL phases')
    east = max(x for x,y in idle)
    for i in range(43,614):
        a,b,w,h = hull(path[i:i+384])
        found = {(j,x,y) for j in range((east-a)//4+1) for x,y in idle
                 if a+4*j<=x<a+w+4*j and b+4*j<=y<b+h+4*j}
        expect = {(1,-33,54)} if 77<=i<229 else {(0,-33,54)} if 461<=i<613 else set()
        if found != expect:
            raise ValueError(('LLRL',i,found,expect))
    print('LLRL, same phase-2 cell in copy one then zero')
    if checkout:
        archived(sched, checkout)


def check(fresh):
    run(HERE,'lake','build','Gap726','GapBlank.Copies')
    names = ['observations','clocks','exterior','solver','multiples','all','schedule',
             'exact_schedule','first','gaps','common','stabilizes','located','coverage',
             'unique','blocks','corner_iff','marked_iff','prevents','column_iff',
             'swing1','swing2','swing3','recoveries','starts_iff','occurrences_iff','census','pass_next','only_original']
    tests = """
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open LastFailure
example : axis.inspect grid at101300 broad ⟨-56,-48,21,52⟩ marks.tail = false := by decide +kernel
example : Diagonal.Band.check ⟨1,1,[(0,27)]⟩ axis marks plan 726 27 3 = false := by decide +kernel
example : Diagonal.Band.check ⟨3,0,[(0,2165)]⟩ axis marks plan 726 27 3 = false := by decide +kernel
example : Diagonal.Contact.check ⟨1,201,228,(-36,-21),2⟩ axis plan 726 3
    (grid.read at101300.board) = false := by decide +kernel
example : Diagonal.Contact.check ⟨3,1709,1771,(-46,-43),3⟩ axis plan 726 3
    (grid.read at101300.board) = false := by decide +kernel
end AtlasFrontier.Short16.LLRRRLRLRRLLLR
"""
    audit = ['AtlasFrontier.Short16.'+WORD+'.'+s for s in names]
    audit.extend('AtlasFrontier.LastFailure.Diagonal.Tail.'+s for s in
                 ['blocker_iff','loss_iff','recovery_iff','transfer','failure_iff','cutoff'])
    audit.extend('AtlasFrontier.LastFailure.LLRL.'+s for s in
                 ['two_corners','copy_cycle','copies'])
    check_axioms(HERE,['Gap726','GapBlank.Copies'],audit,tests)
    exports('Gap726',[('Bands','bands'),('Contacts','contacts'),('Geometry','geometry')])
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Gap726')
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GapBlank.Copies')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument('--numerical',action='store_true')
    parser.add_argument('--decider',type=Path)
    args = parser.parse_args()
    check(args.fresh)
    if args.numerical or args.decider:
        independent(expand('gap726-bands.csv',200),args.decider)
