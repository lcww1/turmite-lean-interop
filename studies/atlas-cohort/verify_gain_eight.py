"""Audit the two first exits, exact bit thresholds and the three-bit checkpoint."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_eight as gen
from generate_gain_only import PADDED
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

P = gen.PLAN
CLOCKS = sorted({P.start, P.stop, *P.exits, *(t+1 for t in P.exits)})


def numerical(golly=None):
    """Replay each endpoint from blank, with the original C++ cell representation."""
    lines = ['import GainEight.Variants', 'import GainEight.Aligned', gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainEight.LLRRLLR', 'open AtlasFrontier.LastFailure.LLRRLLR (band)']
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE, 'c++', '-std=c++17', '-O3', 'replay_frontier.cpp', '-o', exe)
        for t in CLOCKS:
            raw = subprocess.check_output([exe], input=f'{gen.GAIN} {t}\n'.encode())
            header, _, cells = raw.partition(b'\n')
            x,y,h,w,e,s,n = map(int,header.split())
            stride = e-w+1
            if len(cells) != stride*(n-s+1):
                raise ValueError(f'Truncated tape at {t}')
            tape = {(w+i%stride,s+i//stride):v for i,v in enumerate(cells) if v}
            if golly:
                path = golly/f'run-{t}'/'state.json'
                state = json.loads(path.read_text())
                expected = dict(format='turmite-golly-state-v1', rule=gen.GAIN, step=t,
                                head=[x,y,h,1], cells=[[u,v,c] for (u,v),c in tape.items()])
                canonical = json.dumps(state, sort_keys=True, separators=(',', ':'))
                if canonical != json.dumps(expected, sort_keys=True, separators=(',', ':')):
                    raise ValueError(f'Golly endpoint differs at {t}')
                print('Golly endpoint', t, sha256((canonical+'\n').encode()).hexdigest())

            def term(box, bits=4):
                return snapshot(box, bits, (x,y,h), tape, True)

            def same(name, box, bits=4):
                lines.append(f'example : {name} = ({term(box,bits)} : Snapshot) := by decide +kernel')

            if t-1 in P.exits:
                i = P.exits.index(t-1)+1
                lines.append(f'example : MovingReplay.run {gen.GRIDS[i]} (ant band) 1 '
                             f'after{t-1} = some ({term(P.boxes[i])} : Snapshot) := by decide +kernel')
                continue
            same(f'at{t}', P.frame_at(t))
            if t in P.exits:
                i = P.exits.index(t)
                same(f'after{t}', P.boxes[i+1])
                lines.append(f'example : MovingReplay.run grid{i} (ant band) 1 at{t} = none '
                             ':= by decide +kernel')
            if t == P.stop:
                if (w,e,s,n,len(tape)) != (-120,137,-127,122,43810):
                    raise ValueError('Unexpected numerical bounds or support')
                same('compact', gen.EXACT, 3)
                same('aligned', P.boxes[-1], 3)
                same('wide', PADDED)
    run(HERE, 'lake', 'env', 'lean', '--stdin', input='\n'.join(lines)+'\n')
    print('C++ tapes agree at all six clocks. Every crossing rejects the next move in '
          'the old frame and matches the full post-move tape in the enlarged one.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    for path, source in gen.files():
        if source != path.read_text():
            raise ValueError('Regeneration differs at '+str(path))
    run(HERE, 'lake', 'build', 'GainEight')
    names = ['run_iff', 'moving_iff', 'states_iff', 'alphabet_bound', 'budget', 'encodings',
             'growth', 'accepted', 'full', 'three_bits', 'LLRRLLR.replay', 'LLRRLLR.endpoint',
             'LLRRLLR.repacked', 'LLRRLLR.population', 'common', 'reduced', 'final_pose',
             'limits', 'witness', 'possible', 'minimum_tiled', 'optimal_origins',
             'LLRRLLR.aligned_eq', 'aligned_replay', 'compact_endpoint', 'common_replay', 'bridge_iff', 'bridge_compact',
             'arrival', 'verified', 'masked']
    names += [f'LLRRLLR.first_exit{i}' for i in range(len(P.exits))]
    check_axioms(HERE, ['GainEight'], ['AtlasFrontier.GainEight.'+name for name in names],
                 example=gen.SETTINGS+'''
open AtlasFrontier.GainEight AtlasFrontier.GainEight.LLRRLLR
open AtlasFrontier.LastFailure.LLRRLLR (band)
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
def testBits (k n : Nat) :=
  (MovingReplay.run { grid with bits := k } (ant band) n initial).isSome
example : testBits 0 0 ∧ ¬ testBits 0 1 ∧ testBits 1 4 ∧ ¬ testBits 1 5 ∧
    testBits 2 12 ∧ ¬ testBits 2 13 ∧ testBits 3 13 := by decide +kernel
example : pad0.check at4902580 { after4902580 with board := .empty } = false := by decide +kernel
example : widen.check at8388608 { wide with heading := .south } = false := by decide +kernel
''')
    numerical(args.golly)
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'GainEight')
    print('LLRRLLR proved through 8,388,608 moves from blank. '
          '72,280,320 moves remain to the proposed terminal segment.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned highways.csv')
    parser.add_argument('--golly', type=Path, help='directory containing run-<clock>/state.json')
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
