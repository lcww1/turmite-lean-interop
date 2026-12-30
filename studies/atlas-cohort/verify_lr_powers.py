"""Audit the LR-power theorems and compare the five survey entries."""
import argparse
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import subprocess

import generate_lr_powers as gen
from verify_frontier import HERE, SURVEY, check_axioms, run
from verify_gaps import ATLAS, decider

EXAMPLES = """
open AtlasFrontier AtlasFrontier.LastFailure AtlasFrontier.LRPowers
-- The same proof works beyond the five Atlas entries.
example : Good (rule 37 (by decide)) 10152 104 drift :=
  (rectangles _ (by decide : 0 < 1)).mpr (by decide)
example : ¬ Good (rule 37 (by decide)) 10152 208 (4,-4) :=
  fun h => (by decide : ¬ ((2 = 1 ∧ 10077 ≤ 10152 ∧ 10152 < 10153) ∨ 10181 ≤ 10152))
    ((rectangles _ (by decide : 0 < 2)).mp h)
example : ¬ ∃ q v, Good (rule 37 (by decide)) 10180 q v :=
  fun h => (by decide : ¬ ((10077 ≤ 10180 ∧ 10180 < 10153) ∨ 10181 ≤ 10180))
    ((any_rectangle _).mp h)
"""


def simulate(k):
    """Literal phases on an unbounded sparse tape, independent of the packed replay."""
    word = 'LR'*k
    z,d = 0,1j
    board,trace,saved = {},[],{}
    t = 9977 if k==1 else 10077
    multipliers = (1,2,3,7,17)
    for i in range(t+104*max(multipliers)+209):
        if i==t or i-t in [104*m for m in multipliers]:
            saved[i] = board.copy()
        a = board.get(z,0)
        trace.append((z,d,a))
        d *= 1j if word[a]=='L' else -1j
        board[z] = (a+1)%len(word)
        z += d
    for m in multipliers:
        p,delta = 104*m,(2-2j)*m
        def boundary(n):
            return 1+max(i for i,(z,d,a) in enumerate(trace[:-p])
                         if (z+delta,d,a)[:n]!=trace[i+p][:n])
        missed = [i for i in range(9977,len(trace)-p) if trace[i][2]!=trace[i+p][2]]
        if ([boundary(n) for n in (1,2,3)]!=[9976,9977,t] or
                missed!=([] if k==1 else [10075,10076])):
            raise ValueError(f'Clock mismatch at k={k}, m={m}')
        a,b = saved[t],saved[t+p]
        cells = set(a) | {z-delta for z in b}
        left,top = (14,10) if k==1 else (15,9)
        conflict = {z for z in cells if z.real>=left and z.imag<=top and
                    a.get(z,0)!=b.get(z+delta,0)}
        expected = {15-6j,15-1j,16-5j,16-4j,16-3j,16-2j}
        if k==1:
            expected.update({14-7j,14-6j,14-5j,14+5j,14+10j})
            expected.update({14-3j,14-2j,14-1j} if m==1 else {14})
        if k>=3:
            expected.update({15-5j,15-4j,15-3j,15-2j})
        if conflict!=expected:
            raise ValueError(f'Conflict mismatch at k={k}, m={m}')


def index(path):
    with path.open() as stream:
        return {r['rule']:r for r in csv.DictReader(stream)}


def validate(rows,atlas=None):
    survey = index(SURVEY)
    plan = index(HERE/'next-43.csv')
    scan = index(HERE/'gap-scan.csv')
    if atlas:
        if sha256(atlas.read_bytes()).hexdigest()!=ATLAS:
            raise ValueError('Expected Atlas 538579e data/highways.csv')
        catalog = index(atlas)
    if [r['rule'] for r in rows]!=['LR'*k for k in range(2,7)] or (
            {r['rule'] for r in plan.values() if r['group']=='powers'}!={r['rule'] for r in rows}):
        raise ValueError('Unexpected LR shortlist')
    for k,r in enumerate(rows,2):
        w = r['rule']
        if any(r[a]!=b for a,b in survey[w].items()) or r['clock']!='10077':
            raise ValueError('Incorrect survey data for '+w)
        expected = [r[a] for a in ('clock','period','dx','dy')]+[
            '6' if k==2 else '10','1','10153-10180']
        if (plan[w]['replay']!='10181' or any(
                [src[w][a] for a in 'T p dx dy quadrant_conflicts gaps failures'.split()]!=expected
                for src in (plan,scan))):
            raise ValueError('Gap scan differs at '+w)
        if atlas and ([catalog[w][a] for a in
                       'path_onset pose_onset full_onset least_period dx dy trace_rule'.split()]!=
                      ['9976','9977',*expected[:4],r['trace']]):
            raise ValueError('Incorrect Atlas data for '+w)
    for k in (*range(1,8),37):
        simulate(k)


def audit(fresh=False,atlas=None,checkout=None):
    if (gen.ROOT/'Counts.lean').read_text()!=gen.source():
        raise ValueError('Changed departure-count checkpoints')
    run(HERE,'lake','build','LRPowers')
    raw = run(HERE,'lake','env','lean','--run','LRPowersExport.lean',stdout=subprocess.PIPE).stdout
    validate(list(csv.DictReader(StringIO(raw))),atlas)
    names = ('Tally.advance_sound Tally.certify Tally.Segment.state Tally.Segment.trace_sound '
             'root_clock projected positions poses turns count_match first events imprimitive '
             'alternative classified read_agreement observations early late common sizes '
             'root_inventory inventory no_earlier obstruction rectangles spectrum any_rectangle '
             'permanent_start').split()
    check_axioms(HERE,['LRPowers'],['AtlasFrontier.LRPowers.'+n for n in names],EXAMPLES)
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','LRPowers')
    if checkout:
        decider(checkout,"""
for k in range(1,7):
    for m in (1,2,3):
        test('LR'*k,104*m,(2*m,-2*m),
             [(s,(m==1 and 10077<=s<10153) or 10181<=s)
              for s in range(9976,10183)],(1,-1))
""")
    print('Five LR powers verified from blank, eight numerical powers at five multipliers')
    return raw


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--fresh',action='store_true',help='also replay the kernel checker')
    p.add_argument('--atlas',type=Path,help='pinned highways.csv')
    p.add_argument('--decider',type=Path,help='local turmite-autoresearch checkout')
    p.add_argument('--output',type=Path,help='new CSV for the proof export')
    args = p.parse_args()
    raw = audit(args.fresh,args.atlas,args.decider)
    if args.output:
        with args.output.open('x') as f:
            f.write(raw)
