"""Audit the three-bit LLRRLLR prefix and the sampled entrance criterion."""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_twenty_four as gen
from generate_gain_only import PADDED, START, CLOCK
from generate_profiles import run as history
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

P = gen.PLAN
CLOCKS = sorted({P.start, P.stop, *P.exits, *(t+1 for t in P.exits)})
# Numerical predictions only, including the eight remaining one-tile exits.
FORECAST = (28_581_052, 32_035_818, 41_914_193, 42_069_243,
            53_490_032, 64_579_486, 71_175_133, 78_026_023)
APPROACH = CLOCK-62


def sample_check(lines, seed_output):
    """Use unreduced departure membership, including phases that returned to zero."""
    _, before, head, later, bottom = history(gen.GAIN, APPROACH, 12)
    if head != (-169,100,3) or bottom != (-169,94,3):
        raise ValueError('Unexpected approach or arrival pose')
    sample = {(x,y) for y in range(90,93) for x in range(-175,-168)}
    sample.update((x,93) for x in range(-174,-168))
    sample.update((x,94) for x in range(-173,-169))
    if {z for z in before if z[0] <= -169 and z[1] >= 90} != sample:
        raise ValueError('Incorrect departure set in the guarded quadrant')
    if {z for z in sample if before[z] == 0} != {(-173,90),(-173,91),(-172,92)}:
        raise ValueError('Expected three wrapped phases')
    stripe = [(-168,y) for y in range(94,100)]
    if any(before[z] != 3 for z in stripe):
        raise ValueError('Unexpected right turn')
    core = {z:before[z] for z in sample}
    digits = ','.join(f'(({x},{y}),{p})' for (x,y),p in sorted(core.items()))
    lines.append(f'def audited : List (Cell × Nat) := [{digits}]')
    lines.append('example : (audited.all fun (z,p) => decide (z ∈ Columns.sample ∧ '
                 'Columns.digit z = p)) = true := by decide +kernel')
    panel = [(x,y) for y in range(90,100) for x in range(-179,-168)]
    success = 0
    for phases in product(range(7),repeat=6):
        tape = core.copy()
        tape.update(zip(stripe,phases,strict=True))
        x,y,h = head
        for i in range(12):
            old = tape.get((x,y),0)
            tape[x,y] = (old+1)%7
            h = (h + (1 if gen.GAIN[old] == 'R' else -1))%4
            x += (0,1,0,-1)[h]
            y += (1,0,-1,0)[h]
        match = (x,y,h) == bottom and all(tape.get(z,0) == later.get(z,0) for z in panel)
        if match != all(gen.GAIN[p] == 'R' for p in phases):
            raise ValueError('Unexpected panel match for '+str(phases))
        success += match
    if success != 729:
        raise ValueError('Unexpected number of panel matches')
    print('Numerical check of all 117,649 assignments found 729 panel matches.')
    if seed_output:
        seed_output.mkdir(parents=True, exist_ok=False)
        for k in (0, 364, 588, 728):
            seed = {z:q for z,q in core.items() if q}
            seed.update({z:(2,3,6)[(k//3**i)%3] for i,z in enumerate(stripe)})
            data = snapshot((-175,90,8,10), 3, head, seed, True)
            lines.append(f'def input{k} := decode ⟨-175,90,8,10,3⟩ ({data} : Snapshot)')
            lines.append(f'example : Probe.pose input{k} = Probe.pose (Columns.family {k}) ∧ '
                         f'(Columns.tests.all fun z => decide (input{k}.symbols z = '
                         f'(Columns.family {k}).symbols z)) = true := by decide +kernel')
            cells = [[x,y,p] for (x,y),p in seed.items() if p]
            state = dict(format='turmite-golly-state-v1', rule=gen.GAIN, step=0, head=[*head,1],
                         cells=sorted(cells, key=lambda z:(z[1],z[0])))
            canonical = json.dumps(state, sort_keys=True, separators=(',', ':'))
            (seed_output/f'family-{k}.json').write_text(canonical+'\n')
    return before, later


def numerical(golly=None, forecast=False, seed_output=None):
    """Check complete tapes and inclusive write bounds by unit-step C++ replay."""
    lines = ['import GainTwentyFour.Endpoint', 'import GainTwentyFour.Guard', 'import GainSixteen.Condition',
             'import GainTwentyFour.Clocks', gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainTwentyFour AtlasFrontier.GainTwentyFour.LLRRLLR',
             'open AtlasFrontier.LastFailure.LLRRLLR (band start)']
    extra = sorted({*FORECAST, *(t+1 for t in FORECAST), 2**25, 2**26,
                    START, APPROACH, APPROACH+12, CLOCK})
    if forecast or seed_output:
        before, later = sample_check(lines, seed_output)
    frame = P.boxes[-1]
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE, 'c++', '-std=c++17', '-O3', 'replay_frontier.cpp', '-o', exe)
        for t in CLOCKS + (extra if forecast else []):
            raw = subprocess.check_output([exe], input=f'{gen.GAIN} {t}\n'.encode())
            header, _, cells = raw.partition(b'\n')
            x,y,h,w,e,s,n = map(int,header.split())
            stride = e-w+1
            if len(cells) != stride*(n-s+1):
                raise ValueError(f'Truncated tape at {t}')
            tape = {(w+i%stride,s+i//stride):v for i,v in enumerate(cells) if v}
            box = P.frame_at(t) if t <= P.stop else frame
            if not (gen.inside(box,(w,s)) and gen.inside(box,(e,n))):
                raise ValueError(f'Previous write outside frame at {t}')
            if golly:
                path = golly/f'run-{t}'/'state.json'
                state = json.loads(path.read_text())
                expected = dict(format='turmite-golly-state-v1', rule=gen.GAIN, step=t,
                                head=[x,y,h,1], cells=[[u,v,c] for (u,v),c in tape.items()])
                canonical = json.dumps(state, sort_keys=True, separators=(',', ':'))
                if canonical != json.dumps(expected, sort_keys=True, separators=(',', ':')):
                    raise ValueError(f'Golly endpoint differs at {t}')
                print('Golly endpoint', t, sha256((canonical+'\n').encode()).hexdigest())

            def term(rect, bits=3):
                return snapshot(rect, bits, (x,y,h), tape, True)

            def same(name, rect, bits=3):
                lines.append(f'example : {name} = ({term(rect,bits)} : Snapshot) := by decide +kernel')

            if t > P.stop:
                if t in FORECAST:
                    if gen.inside(frame,(x,y)):
                        raise ValueError(f'No exit at {t}')
                    l,b,width,height = frame
                    frame = (l-16*(h==3), b-16*(h==2), width+16*(h%2), height+16*(1-h%2))
                    if not gen.inside(frame,(x,y)):
                        raise ValueError(f'Unexpected direction at {t}')
                    print('Predicted exit', t, (x,y,gen.FACES[h]), 'new frame', frame)
                if t == START:
                    same('GainOnly.late', PADDED, 4)
                if t in (APPROACH, APPROACH+12):
                    field = before if t == APPROACH else later
                    if {z:p for z,p in field.items() if p} != tape:
                        raise ValueError(f'History mismatch at {t}')
                if t == APPROACH:
                    same('GainOnly.point 85', PADDED, 4)
                    lines.append('def approachSample : Snapshot := '+term(PADDED))
                    lines.append('example : accepts GainSixteen.destination approachSample = true '
                                 ':= by decide +kernel')
                    lines.append('example : accepts GainSixteen.destination '
                                 '{ approachSample with heading := .east } = false := by decide +kernel')
                if t == CLOCK:
                    if frame != PADDED or tape.get((-168,94)) != 4:
                        raise ValueError('Unexpected terminal frame or phase')
                    same('GainOnly.atClock', PADDED, 4)
                    lines.append('def numericalProposal : Snapshot := '+term(PADDED))
                    lines.append('example : GainSixteen.acceptsAll numericalProposal = true := by decide +kernel')
                continue
            if t-1 in P.exits:
                i = P.exits.index(t-1)+1
                lines.append(f'example : MovingReplay.run {gen.GRIDS[i]} (ant band) 1 '
                             f'after{t-1} = some ({term(P.boxes[i])} : Snapshot) := by decide +kernel')
                continue
            same(f'at{t}', box)
            if t in P.exits:
                i = P.exits.index(t)
                if (x,y,h) != P.landings[i] or gen.inside(box,(x,y)):
                    raise ValueError(f'Incorrect exit at {t}')
                same(f'after{t}', P.boxes[i+1])
                lines.append(f'example : MovingReplay.run grid{i} (ant band) 1 at{t} = none '
                             ':= by decide +kernel')
            if t == P.stop:
                if (w,e,s,n,len(tape)) != (-155,168,-165,154,70903):
                    raise ValueError('Unexpected numerical bounds or support')
                same('compact', gen.EXACT)
                same('wide', PADDED)
    run(HERE, 'lake', 'env', 'lean', '--stdin', input='\n'.join(lines)+'\n')
    print(f'C++ tapes match all {len(CLOCKS)} clocks, including both sides of every frame change.')
    if forecast:
        print(f'Numerical checks at {len(extra)} later clocks agree with both entrance tests. '
              'No additional moves from blank were proved.')


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainTwentyFour AtlasFrontier.GainTwentyFour.LLRRLLR
open AtlasFrontier.LastFailure.LLRRLLR (band start)
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
example : grid.bits = 3 ∧ GainSixteen.destination.bits = 3 := by decide +kernel
example : pad0.check at18016928 { after18016928 with board := .empty } = false := by decide +kernel
example : widen.check at25165824 { wide with heading := .south } = false := by decide +kernel
example : (List.range 7).filter (fun i => GainSixteen.acceptsAll (GainSixteen.sample i)) =
    [0,3,4] := by decide +kernel
example : (List.range 7).filter (fun i => decide (Columns.right i)) = [2,3,6] := by decide +kernel
example : Columns.allow (-169,94) = false ∧ Columns.allow (-173,90) = true := by decide +kernel
example : accepts grid initial = false := by decide +kernel
def edited (z : Cell) (q : Nat) : Snapshot :=
  let x := GainOnly.point 85
  { x with board := SparseReplay.put Supplied.frame x.board z q }
example : accepts Supplied.frame (edited (-173,90) 1) = false := by decide +kernel
example : accepts Supplied.frame (edited (-168,94) 1) = false := by decide +kernel
example : accepts Supplied.frame (edited (-168,94) 6) = true := by decide +kernel
'''


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    for path, source in gen.files():
        if source != path.read_text():
            raise ValueError('Regeneration differs at '+str(path))
    run(HERE, 'lake', 'build', 'GainTwentyFour')
    names = ['growth', 'accepted', 'full', 'LLRRLLR.replay', 'LLRRLLR.endpoint',
             'LLRRLLR.repacked', 'LLRRLLR.population', 'common', 'reduced', 'final_pose',
             'limits', 'witness', 'possible', 'minimum_tiled', 'optimal_origins',
             'Probe.retained', 'Probe.turns_iff', 'Probe.endpoint',
             'Columns.ten', 'Columns.unique', 'Columns.forced', 'Columns.once',
             'Columns.size', 'Columns.sampled', 'Columns.right_test', 'Columns.match_iff',
             'Columns.target_orbit', 'Columns.target_iff', 'Columns.post_phase',
             'Columns.arrival_iff', 'Columns.four_clocks', 'Columns.prepared', 'Columns.test',
             'Columns.distinct', 'Columns.enters', 'Columns.exactly', 'Columns.recorded',
             'Columns.distinguished', 'Columns.classification', 'Columns.reference', 'Columns.same',
             'Columns.onsets', 'Columns.Candidate.classification', 'Columns.Candidate.same',
             'Columns.Candidate.onsets', 'Columns.persistent', 'Columns.Candidate.persistent',
             'Columns.separate', 'Columns.Candidate.agree_iff', 'Columns.Candidate.representative',
             'Columns.count', 'Columns.Candidate.essential', 'Columns.Candidate.certifies_iff',
             'Columns.Candidate.minimum', 'vertical', 'height_fork', 'above',
             'Supplied.digit', 'Supplied.valid', 'Supplied.guarded', 'Supplied.checked', 'Supplied.threes', 'Supplied.initial_clear',
             'Supplied.clear', 'Supplied.candidate_ok', 'Supplied.classification', 'Supplied.trace',
             'Supplied.onsets', 'Supplied.finite', 'Supplied.rectangle', 'Supplied.any_rectangle',
             'Supplied.spectrum', 'supplied', 'representative',
             'SeedRectangle.agrees', 'SeedRectangle.repeats', 'SeedRectangle.of_region',
             'SeedRectangle.resume', 'SeedRectangle.blank_iff', 'Columns.Candidate.path_at',
             'Columns.Candidate.safe_region', 'Columns.Candidate.marked', 'Columns.Candidate.persist',
             'Columns.Candidate.future', 'Columns.Candidate.admissible', 'Columns.Candidate.lower',
             'Columns.Candidate.spectrum', 'Columns.Candidate.rectangle', 'Columns.Candidate.any_rectangle',
             'Columns.spectrum', 'Columns.rectangle', 'Columns.any_rectangle',
             'comparison', 'multiples', 'Columns.Candidate.allowed_lag', 'Columns.Candidate.clocks',
             'clocks', 'Supplied.clocks',
             'tested', 'prefix_guard', 'untouched', 'continued_iff', 'continued_clocks',
             'check_iff', 'check_clocks', 'compact_endpoint', 'common_replay',
             'bridge_iff', 'bridge_compact', 'arrival', 'verified', 'masked_iff', 'masked',
             'bridge_implies_masked', 'guarded', 'clear', 'approach_eq', 'column_iff',
             'by_columns', 'certify']
    names += [f'LLRRLLR.first_exit{i}' for i in range(len(P.exits))]
    check_axioms(HERE, ['GainTwentyFour'], ['AtlasFrontier.GainTwentyFour.'+name for name in names],
                 example=EXAMPLES)
    numerical(args.golly, args.forecast, args.seed_output)
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'GainTwentyFour')
    print('LLRRLLR proved through 25,165,824 moves from blank. '
          '55,503,104 moves remain to the proposed terminal segment.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned highways.csv')
    parser.add_argument('--golly', type=Path, help='directory containing run-<clock>/state.json')
    parser.add_argument('--forecast', action='store_true', help='numerically check 22 later clocks')
    parser.add_argument('--seed-output', type=Path, help='new directory for four sample Golly seed inputs')
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
