"""Audit the conditional north gain, verified blank prefix and detached terminal segment."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_only as gen
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gaps import ATLAS

STATES = {
    gen.PREFIX[0]: ('wide', 20_653),
    gen.START: ('late', 103_287),
    80_669_024: (None, 103_294),
    gen.CLOCK: ('atClock', 103_298),
}


def atlas_check(path):
    if sha256(path.read_bytes()).hexdigest() != ATLAS:
        raise ValueError('Expected Atlas 538579e data/highways.csv')
    with path.open() as f:
        row, = (r for r in csv.DictReader(f) if r['rule'] == gen.GAIN)
    if [int(row[k]) for k in ('path_onset', 'pose_onset', 'full_onset',
                               'least_period', 'dx', 'dy')] != [
            80_669_024, 80_669_025, gen.CLOCK, 204, -2, 2]:
        raise ValueError('Unexpected LLRRLLR row')


def numerical(golly=()):
    """Compare the exact computed tapes, including zeros and incoming headings."""
    scripts = ['import GainOnly.Terminal',
               'open AtlasFrontier.GainOnly TurmiteInterop.SparseReplay',
               gen.SETTINGS]
    endpoints = {}
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE, 'c++', '-std=c++17', '-O3', 'replay_frontier.cpp', '-o', exe)
        for t, (name, count) in STATES.items():
            data = subprocess.check_output([exe], input=f'{gen.GAIN} {t}\n'.encode())
            header, _, cells = data.partition(b'\n')
            x,y,h,w,e,s,n = map(int, header.split())
            stride = e-w+1
            tape = {(w+i%stride,s+i//stride):v for i,v in enumerate(cells) if v}
            if len(cells) != stride*(n-s+1) or len(tape) != count:
                raise ValueError(f'Unexpected numerical tape at {t}')
            if name:
                term = snapshot(gen.PADDED, 4, (x,y,h), tape, True)
                scripts.append(f'example : {name} = ({term} : Snapshot) := by decide +kernel')
            # The bridge format orders the substrate by y, then x. replay_frontier
            # writes cells in exactly that order. The ant carries its own heading.
            endpoints[t] = dict(format='turmite-golly-state-v1', rule=gen.GAIN,
                                step=t, head=[x,y,h,1],
                                cells=[[u,v,c] for (u,v),c in tape.items()])
    run(HERE, 'lake', 'env', 'lean', '--stdin', input='\n'.join(scripts)+'\n')
    for path in golly:
        state = json.loads(path.read_text())
        t = state['step']
        canonical = json.dumps(state, sort_keys=True, separators=(',', ':'))
        if t not in endpoints or canonical != json.dumps(
                endpoints[t], sort_keys=True, separators=(',', ':')):
            raise ValueError(f'Golly endpoint differs at {t}')
        print('Golly endpoint', t, sha256((canonical+'\n').encode()).hexdigest())
    print('The C++ replay agrees with all three Lean tapes.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    for path, data in gen.files():
        if path.read_text() != data:
            raise ValueError('Regeneration differs at '+str(path))
    run(HERE, 'lake', 'build', 'GainOnly')
    names = ['north_gain', 'Test.sound', 'masked_entry', 'layout', 'counts',
             'terminal', 'checks', 'at_clock', 'from_late', 'LLRRLLR.replay',
             'transported', 'from_prefix', 'paired_sound', 'boundary', 'clocks',
             'arrival', 'verified']
    # A disturbed pose, a single in-scope digit and a missing mask must fail.
    check_axioms(HERE, ['GainOnly'], ['AtlasFrontier.GainOnly.'+n for n in names],
                 example=gen.SETTINGS+'''
open AtlasFrontier.GainOnly AtlasFrontier.LastFailure.LLRRLLR
open TurmiteInterop.SparseReplay
example : accepts start tests { atClock with heading := .north } = false := by decide +kernel
example : accepts start tests { atClock with
    board := put pad.target atClock.board (-169,95) 0 } = false := by decide +kernel
example : complete screen 4 band start tests.tail = false := by decide +kernel
''')
    numerical(args.golly)
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'GainOnly')
    print('LLRRLLR verified from blank for 2,097,152 moves. '
          'The middle 78,571,776 moves remain a premise before the last 147.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned highways.csv')
    parser.add_argument('--golly', type=Path, action='append', default=[],
                        help='canonical Golly bridge state.json, repeatable')
    parser.add_argument('--fresh', action='store_true', help='replay the full proof closure')
    audit(parser.parse_args())
