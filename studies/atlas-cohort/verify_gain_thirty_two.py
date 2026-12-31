"""Audit the three-bit LLRRLLR prefix and the three-tile approach test."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_thirty_two as gen
from verify_gain_twenty_four import sample_check
from generate_gain_only import PADDED, START, CLOCK
from generate_profiles import run as history
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

P = gen.PLAN
CLOCKS = sorted({P.start, P.stop, *P.exits, *(t+1 for t in P.exits)})
# Numerical predictions only, including the six remaining one-tile exits.
FORECAST = (41_914_193, 42_069_243, 53_490_032, 64_579_486, 71_175_133, 78_026_023)
APPROACH = CLOCK-62
ALIGNED = (-191,-198,400,400)


def probe_mask(lines, tape, probes):
    """Mutate one bit at a time on the numerical approach. Ignore invalid phases."""
    mask = expected = 0
    for x,y in probes:
        phase = tape.get((x,y),0)
        shift = 3*((x-ALIGNED[0])%16 + 16*((y-ALIGNED[1])%16))
        for j in range(3):
            changed = phase ^ (1 << j)
            if changed < 7 and (x != -168 or gen.GAIN[changed] == 'L'):
                mask |= 1 << (shift+j)
                expected |= (phase & (1 << j)) << shift
    if mask.bit_count() != 90:
        raise ValueError('Unexpected number of critical bits')
    lines.append(f'example : Bits.mask = {mask} ∧ Bits.template = {expected} := by decide +kernel')
    print('Ninety independent one-bit changes break the guarded approach test.')


def numerical(golly=None, forecast=False, seed_output=None):
    """Check complete tapes and inclusive write bounds by unit-step C++ replay."""
    lines = ['import GainThirtyTwo.Endpoint', 'import GainThirtyTwo.Mask',
             'import GainSixteen.Condition', gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainTwentyFour AtlasFrontier.GainThirtyTwo AtlasFrontier.GainThirtyTwo.LLRRLLR',
             'open AtlasFrontier.LastFailure.LLRRLLR (band start)']
    extra = sorted({*FORECAST, *(t+1 for t in FORECAST), 2**26,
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
                if not (gen.inside(rect,(w,s)) and gen.inside(rect,(e,n))):
                    raise ValueError(f'Incomplete alternate frame at {t}')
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
                    lines.append('def lateThree : Snapshot := '+term(PADDED))
                    lines.append('def lateOne : Snapshot := '+term(ALIGNED))
                    lines.append('example : Bits.fast lateOne 85 = true := by decide +kernel')
                    lines.append('example : Projection.oneTile lateOne 85 = some Projection.expected '
                                 ':= by decide +kernel')
                    lines.append('example : Projection.threeTiles lateThree 85 = some Projection.expected '
                                 ':= by decide +kernel')
                if t in (APPROACH, APPROACH+12):
                    field = before if t == APPROACH else later
                    if {z:p for z,p in field.items() if p} != tape:
                        raise ValueError(f'History mismatch at {t}')
                if t == APPROACH:
                    same('GainOnly.point 85', PADDED, 4)
                    # Independently pack the 31 phases in row order, then the six stripe cells.
                    core = sorted((z for z in before if z[0] <= -169 and z[1] >= 90),
                                  key=lambda z: (z[1],z[0]))
                    probes = core + [(-168,j) for j in range(99,93,-1)]
                    code = sum(tape.get(z,0) << (3*i) for i,z in enumerate(probes))
                    bounds = (min(x for x,y in tape),min(y for x,y in tape),
                              max(x for x,y in tape),max(y for x,y in tape))
                    if bounds != (-189,-197,201,189):
                        raise ValueError('Incorrect approach bounds')
                    if len(probes) != 37 or code != 0x36db6912e5889646471ac438d821:
                        raise ValueError('Incorrect 37-site projection')
                    print(f'Predicted guarded projection {code:#x}.')
                    probe_mask(lines, tape, probes)
                    lines.append(f'example : Projection.observed = {code} := by decide +kernel')
                    lines.append('def approachSample : Snapshot := '+term(PADDED))
                    lines.append('example : Projection.threeTiles approachSample 0 = some Projection.expected '
                                 ':= by decide +kernel')
                    lines.append('example : Projection.threeTiles approachSample 1 = none := by decide +kernel')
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
                if (w,e,s,n,len(tape)) != (-165,180,-179,167,82611):
                    raise ValueError('Unexpected numerical bounds or support')
                same('compact', gen.EXACT)
                same('wide', PADDED)
    run(HERE, 'lake', 'env', 'lean', '--stdin', input='\n'.join(lines)+'\n')
    print(f'C++ tapes match all {len(CLOCKS)} clocks, including both sides of every frame change.')
    if forecast:
        print(f'Numerical checks at {len(extra)} later clocks agree with the entrance and projected approach tests. '
              'No additional moves from blank were proved.')


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainTwentyFour AtlasFrontier.GainThirtyTwo AtlasFrontier.GainThirtyTwo.LLRRLLR
open AtlasFrontier.LastFailure.LLRRLLR (band start)
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
example : grid.bits = 3 ∧ GainSixteen.destination.bits = 3 := by decide +kernel
example : pad0.check at28581052 { after28581052 with board := .empty } = false := by decide +kernel
example : AtlasFrontier.GainThirtyTwo.widen.check at33554432 { wide with heading := .south } = false := by decide +kernel
example : (List.range 7).filter (fun i => GainSixteen.acceptsAll (GainSixteen.sample i)) =
    [0,3,4] := by decide +kernel
example : (List.range 7).filter (fun i => decide (Columns.right i)) = [2,3,6] := by decide +kernel
example : Columns.allow (-169,94) = false ∧ Columns.allow (-173,90) = true := by decide +kernel
example : accepts grid initial = false := by decide +kernel
example : Projection.acceptsWord (Projection.observed + 1) = false := by decide +kernel
example : Projection.acceptsWord (Projection.observed + 8^37) = false := by decide +kernel
example : Projection.acceptsWord (Projection.observed - 8^31) = true := by decide +kernel
example : Projection.acceptsWord (Projection.observed - 2*8^31) = false := by decide +kernel
example : Projection.check initial = false := by decide +kernel
'''


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    for path, source in gen.files():
        if source != path.read_text():
            raise ValueError('Regeneration differs at '+str(path))
    run(HERE, 'lake', 'build', 'GainThirtyTwo')
    names = ['growth', 'accepted', 'full', 'LLRRLLR.replay', 'LLRRLLR.endpoint',
             'LLRRLLR.repacked', 'LLRRLLR.population', 'common', 'reduced', 'final_pose',
             'limits', 'witness', 'possible', 'minimum_tiled', 'optimal_origins',
             'transported', 'compact_endpoint', 'common_replay',
             'bridge_iff', 'bridge_compact', 'arrival', 'verified', 'masked_iff', 'masked',
             'bridge_implies_masked', 'prefix_guard', 'guarded', 'clear', 'approach_eq',
             'captured', 'remaining', 'partial_iff', 'by_partial', 'certify',
             'Projection.width', 'Projection.accepted_iff', 'Projection.entrance',
             'Projection.represents', 'Projection.unique', 'Projection.proposed',
             'Projection.positive', 'Projection.layout', 'Projection.phases',
             'Projection.extract_word', 'Projection.check_iff', 'Projection.necessary_and_sufficient',
             'Projection.equivalent', 'Projection.sound', 'Projection.allowed_iff',
             'Projection.permitted_tail', 'Projection.valid_at', 'Projection.view_iff',
             'Projection.demo', 'Projection.succeeds', 'Projection.pack_eq',
             'Projection.alignment', 'Projection.placements', 'Projection.one_word',
             'Projection.one_equivalent', 'certify_fast', 'Bits.size', 'Bits.member',
             'Bits.local_iff', 'Bits.necessary_and_sufficient', 'Bits.minimum', 'Bits.count',
             'Bits.exact_mask', 'Bits.check_iff', 'Bits.fast_iff', 'Bits.invalid']
    names += [f'LLRRLLR.first_exit{i}' for i in range(len(P.exits))]
    check_axioms(HERE, ['GainThirtyTwo'], ['AtlasFrontier.GainThirtyTwo.'+name for name in names],
                 example=EXAMPLES)
    numerical(args.golly, args.forecast, args.seed_output)
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'GainThirtyTwo')
    print('LLRRLLR proved through 33,554,432 moves from blank. '
          '47,114,496 moves remain to the proposed terminal segment.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned highways.csv')
    parser.add_argument('--golly', type=Path, help='directory containing run-<clock>/state.json')
    parser.add_argument('--forecast', action='store_true', help='numerically check 17 later clocks')
    parser.add_argument('--seed-output', type=Path, help='new directory for four sample Golly seed inputs')
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
