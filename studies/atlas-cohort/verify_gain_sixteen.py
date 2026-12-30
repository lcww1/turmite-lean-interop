"""Audit the three-bit gain replay, reverse transfer and one-cell criterion."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_sixteen as gen
from generate_gain_only import PADDED, START, CLOCK
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

P = gen.PLAN
SPLIT_CHECKS = {t+d for t in gen.SPLITS for d in (-1024,0,1024)}
CLOCKS = sorted({P.start, P.stop, *P.exits, *(t+1 for t in P.exits), *SPLIT_CHECKS})
# Numerical predictions only, including the twelve remaining one-tile exits.
FORECAST = (18_016_928, 20_989_677, 21_595_974, 24_713_723, 28_581_052, 32_035_818,
            41_914_193, 42_069_243, 53_490_032, 64_579_486, 71_175_133, 78_026_023)


def seed_inputs(exe, lines):
    """Reconstruct both proposed finite seeds independently of Lean's tile packing."""
    raw = subprocess.check_output([exe], input=f'{gen.GAIN} {CLOCK-50}\n'.encode())
    header, _, cells = raw.partition(b'\n')
    x,y,h,w,e,s,n = map(int,header.split())
    if (x,y,h) != (-169,94,3) or len(cells) != (e-w+1)*(n-s+1):
        raise ValueError('Unexpected numerical seed reference')
    core = {(u,v):cells[u-w+(v-s)*(e-w+1)] for v in range(90,100) for u in range(-179,-168)}
    seeds = {}
    for r in (False,True):
        name = str(r).lower()
        phase = 4 if r else 1
        head = (-168,95 if r else 93,3 if r else 1)
        board = {z:c for z,c in core.items() if c}
        board[-168,93 if r else 95] = 1
        if r:
            board[-168,94] = 3
        data = snapshot((-179,90,12,10),3,head,board,True)
        lines.append(f'example : Seeds.plant {name} = ({data} : Snapshot) := by decide +kernel')
        seeds[phase] = dict(format='turmite-golly-state-v1', rule=gen.GAIN, step=0,
                            head=[*head,1], cells=sorted([[u,v,c] for (u,v),c in board.items()],
                                                       key=lambda z:(z[1],z[0])))
    return seeds


def numerical(golly=None, forecast=False, seed_output=None):
    """Check actual tapes and inclusive departure bounds by unit-step C++ replay."""
    lines = ['import GainSixteen.Endpoint', 'import GainSixteen.Condition',
             'import GainSixteen.SeedOnsets', 'import GainSixteen.Block8994816',
             'import GainSixteen.Block12763136', gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainSixteen AtlasFrontier.GainSixteen.LLRRLLR',
             'open AtlasFrontier.LastFailure.LLRRLLR (band start)']
    extra = sorted({*FORECAST, *(t+1 for t in FORECAST), 2**25, 2**26, START, CLOCK})
    frame = P.boxes[-1]
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE, 'c++', '-std=c++17', '-O3', 'replay_frontier.cpp', '-o', exe)
        seeds = seed_inputs(exe, lines)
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
                if t == CLOCK:
                    if frame != PADDED or tape.get((-168,94)) != 4:
                        raise ValueError('Unexpected terminal frame or phase')
                    same('GainOnly.atClock', PADDED, 4)
                    lines.append('def numericalProposal : Snapshot := '+term(PADDED))
                    lines.append('example : acceptsAll numericalProposal = true := by decide +kernel')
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
                if (w,e,s,n,len(tape)) != (-141,157,-149,140,58498):
                    raise ValueError('Unexpected numerical bounds or support')
                same('compact', gen.EXACT)
                same('wide', PADDED)
    run(HERE, 'lake', 'env', 'lean', '--stdin', input='\n'.join(lines)+'\n')
    if seed_output:
        seed_output.mkdir(parents=True, exist_ok=False)
        for phase, state in seeds.items():
            canonical = json.dumps(state, sort_keys=True, separators=(',', ':'))
            (seed_output/f'phase-{phase}.json').write_text(canonical+'\n')
    print('C++ tapes match all 20 clocks, including both sides of every frame change.')
    if forecast:
        print('Numerical forecast only. The two proposed terminal tapes and the extra '
              'phase 4 agree. No additional moves from blank were proved.')


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainSixteen AtlasFrontier.GainSixteen.LLRRLLR
open AtlasFrontier.LastFailure.LLRRLLR (band start)
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
example : grid.bits = 3 ∧ destination.bits = 3 := by decide +kernel
example : pad0.check at8425289 { after8425289 with board := .empty } = false := by decide +kernel
example : widen.check at16777216 { wide with heading := .north } = false := by decide +kernel
example : GainOnly.complete GainOnly.screen 3 band start tests.tail = false := by decide +kernel
def unrelated : GainOnly.Test := ⟨470,7 <<< 672,4 <<< 672⟩
example : GainOnly.complete GainOnly.screen 3 band start (unrelated :: tests) = true := by decide +kernel
example : ExactMask.precise GainOnly.screen 3 band start unrelated = false := by decide +kernel
example : acceptsAll { sample 4 with heading := .east } = false := by decide +kernel
example : (List.range 7).filter (fun i => acceptsAll (sample i)) = [0,3,4] := by decide +kernel
'''


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    for path, source in gen.files():
        if source != path.read_text():
            raise ValueError('Regeneration differs at '+str(path))
    run(HERE, 'lake', 'build', 'GainSixteen')
    names = ['growth', 'accepted', 'full', 'LLRRLLR.replay', 'LLRRLLR.endpoint',
             'LLRRLLR.part8993792', 'LLRRLLR.part8994816',
             'LLRRLLR.part12751872', 'LLRRLLR.part12752896',
             'LLRRLLR.repacked', 'LLRRLLR.population', 'common', 'reduced', 'final_pose',
             'limits', 'witness', 'possible', 'minimum_tiled', 'optimal_origins',
             'Reverse.one_step', 'Reverse.pullback', 'Reverse.match_iff',
             'Ray.reference', 'Ray.earlier', 'Ray.middle', 'Ray.previous',
             'outside', 'extra_phase', 'fork', 'boundary_iff', 'proved_iff', 'claim_iff',
             'layout', 'keys', 'distinguishes', 'ExactMask.necessary', 'ExactMask.iff_entry',
             'ExactMask.computed', 'admission_iff', 'extra_iff', 'exact_test', 'terminal_iff',
             'Seeds.finite', 'Seeds.reaches', 'Seeds.entrance', 'Seeds.difference',
             'Seeds.comparisons', 'Seeds.evidence', 'Seeds.panel_match', 'Seeds.common_future',
             'Seeds.same_readings', 'Seeds.classification',
             'Seeds.periodic', 'Seeds.onsets',
             'compact_endpoint', 'common_replay', 'bridge_iff', 'bridge_compact',
             'arrival', 'verified', 'masked_iff', 'masked', 'masked_compact', 'bridge_implies_masked']
    names += [f'LLRRLLR.first_exit{i}' for i in range(len(P.exits))]
    check_axioms(HERE, ['GainSixteen'], ['AtlasFrontier.GainSixteen.'+name for name in names],
                 example=EXAMPLES)
    numerical(args.golly, args.forecast, args.seed_output)
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'GainSixteen')
    print('LLRRLLR proved through 16,777,216 moves from blank. '
          '63,891,712 moves remain to the proposed terminal segment.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned highways.csv')
    parser.add_argument('--golly', type=Path, help='directory containing run-<clock>/state.json')
    parser.add_argument('--forecast', action='store_true', help='numerically check 28 later clocks')
    parser.add_argument('--seed-output', type=Path, help='new directory for two verified Golly seed inputs')
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
