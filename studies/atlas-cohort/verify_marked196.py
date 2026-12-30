"""Reproduce the corner theorem, proof tables and independent physical checks."""
import argparse
import csv
from collections import Counter
from pathlib import Path
from subprocess import PIPE

from generate_profiles import run as replay, hull
from verify_frontier import HERE, run, check_axioms
from verify_gap_blank import numerical, records, schedule
from verify_gaps import decider

WORD, T, P = 'LLLLLRLLLRLRLLR', 86451, 196


def expand(file, last):
    """Check the half-open intervals, expanding the final ray up to last."""
    sched = {}
    with (HERE / file).open() as src:
        for r in csv.DictReader(src):
            lo, hi = int(r['first_multiplier']), int(r['last_multiplier'] or last)
            a, b = int(r['failed_from']), int(r['failed_until'])
            if not 1 <= lo <= hi <= last or not 0 <= a < b:
                raise ValueError(r)
            for m in range(lo, hi+1):
                v = sched.setdefault(m, [])
                if (not v and a) or (v and a <= v[-1][1]):
                    raise ValueError((m, a, b))
                v.append((a, b))
    if set(sched) != set(range(1, last+1)):
        raise ValueError('Missing multiplier')
    return sched


def previous(rule, sched):
    records(False)
    with (HERE/'gap-blank.csv').open() as src:
        row, = [r for r in csv.DictReader(src) if r['rule'] == rule]
    if {m:s for m,s in sched.items() if m == 1 or len(s)>1} != schedule(row['schedules']):
        raise ValueError('Changed numerical prediction')


def physical():
    path, board, _, _, _ = replay(WORD,T,P)
    marks = sorted((x,y,c) for (x,y),c in board.items()
                   if x >= -24 and y >= 28 and x-y > -43 and c)
    if len(marks)!=45 or max(x-y for x,y in path) != -43:
        raise ValueError('Changed quadrant')
    cells = 'x,y,phase\n'+''.join(f'{x},{y},{c}\n' for x,y,c in marks)
    return path, board, cells


def independent(sched, checkout):
    previous(WORD, sched)
    numerical((WORD,T,P,2,2,sched), set(sched))
    _, board, cells = physical()
    if cells != (HERE/'marked196-cells.csv').read_text():
        raise ValueError('Numerical overlay differs')
    with (HERE/'marked196-contacts.csv').open() as src:
        contacts = [(int(m),int(i),int(x),int(y),int(c)) for m,a,b,x,y,c
                    in list(csv.reader(src))[1:] for i in range(int(a),int(b))]
    # Literal consecutive departures, without extrapolating the 196-move trace.
    path, *_ = replay(WORD, T, 13*P+426)
    found = []
    for m in (3,4):
        for i in range(33,426):
            x,y,w,_ = hull(path[i:i+P*m])
            x += w-1
            c = board.get((x,y),0)
            if c:
                if x-y <= -43 or (x,y) in path:
                    raise ValueError('Corner is not separated')
                found.append((m,i,x,y,c))
    if contacts != found or Counter(r[0] for r in found) != {3:12,4:334}:
        raise ValueError('Literal marked corners differ')
    x,y,w,_ = hull(path[33:33+13*P])
    if (x+w-1,y)!=(9,28) or board.get((9,28),0):
        raise ValueError('Expected an empty corner during the initial wait')
    print('Matched all 346 interrupted starts, plus the blank corner control')
    # The LLRL comparison is at twice the observation period. Even
    # the entire forward corner ray is empty at the loss.
    path, board, *_ = replay('LLRL',257040,768)
    x,y,w,h = hull(path)
    if ((x+w-1,y)!=(-26,57) or board.get((-26,59))!=2 or
            any(x>=-26 and x+26==y-57 and (x+26)%8==0 and c for (x,y),c in board.items())):
        raise ValueError('LLRL blank corner control')
    if checkout:
        tests, count = [], 0
        for m in [*range(1,9),13]:
            spans = sched[m]
            starts = {u+j for a,b in spans for u in (a,b) for j in (-1,0)}
            if m in (3,4):
                starts.update(range(33,426))
            starts.add(33)
            trials = [(T+i, i>=0 and not any(a<=i<b for a,b in spans)) for i in sorted(starts)]
            tests.append(f'test({WORD!r},{P*m},({2*m},{2*m}),{trials!r},(1,-1))')
            count += 2*len(trials)
        tests.append("test('LLRL',768,(8,8),[(257039,True),(257040,False),"
                     "(257051,False),(257401,False),(257402,True)],(1,-1))")
        count += 10
        decider(checkout, '\n'.join(tests))
        print(count, 'archived checker comparisons including reflected cases')


def exports(prefix, modules):
    for module, name in modules:
        data = run(HERE,'lake','env','lean','--run',prefix+module+'Export.lean',stdout=PIPE).stdout
        if data != (HERE/(prefix.lower()+'-'+name+'.csv')).read_text():
            raise ValueError('Changed Lean export '+name)


def check(fresh):
    run(HERE, 'lake','build','Marked196')
    names = ['proved','exterior','solver','multiples','all','schedule','exact_schedule',
             'first','gaps','common','stabilizes','located','coverage','unique','blocks',
             'corner_iff','marked_iff','omitted','shared','early','explains',
             'obstruction_iff','last_mark']
    tests = """
namespace AtlasFrontier.Short30.LLLLLRLLLRLRLLR
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open LastFailure
example : axis.inspect grid at86451 broad ⟨-24,28,48,5⟩ marks.tail = false := by decide +kernel
example : Diagonal.Band.check ⟨3,3,[(0,33)]⟩ axis marks plan 196 33 3 = false := by decide +kernel
example : Diagonal.Band.check ⟨6,0,[(0,425)]⟩ axis marks plan 196 33 3 = false := by decide +kernel
example : Diagonal.Contact.check ⟨4,89,216,(-8,28),5⟩ axis plan 196 3
    (grid.read at86451.board) = false := by decide +kernel
example : Diagonal.Contact.check ⟨3,411,423,(-7,30),5⟩ axis plan 196 3
    (grid.read at86451.board) = false := by decide +kernel
end AtlasFrontier.Short30.LLLLLRLLLRLRLLR
"""
    audit = ['AtlasFrontier.Short30.'+WORD+'.'+s for s in names]
    audit.extend('AtlasFrontier.LastFailure.Diagonal.'+s for s in ['Edges.blocked','Contact.sound'])
    audit.extend('AtlasFrontier.LastFailure.Diagonal.Tail.'+s for s in
                 ['monotone','loss_iff','recovery_iff'])
    audit.extend('AtlasFrontier.LastFailure.LLRL.'+s for s in
                 ['empty_ray','first_twelve','double_schedule','two_edges','blank_corner_gap'])
    check_axioms(HERE,['Marked196'],audit,tests)
    exports('Marked196',[('Bands','bands'),('Contacts','contacts'),('Geometry','geometry')])
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Marked196')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument('--numerical',action='store_true')
    parser.add_argument('--decider',type=Path)
    args = parser.parse_args()
    check(args.fresh)
    if args.numerical or args.decider:
        independent(expand('marked196-bands.csv',200), args.decider)
