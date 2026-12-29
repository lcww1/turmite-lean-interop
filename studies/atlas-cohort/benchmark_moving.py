"""Benchmark the same blank walks under three Lean checkers. Emit CSV to stdout.

Each isolated Control module imports only TurmiteInterop.MovingReplay, including
the dense and tiled dependencies. No study proof or prefix is imported. The
512, 2048 and 4096 measurements all start at zero in the same 32 × 32 frame.
The moving and sparse cases have identical literal checkpoints and proof
trees. Only the theorem that checks each segment changes.

Timings include startup and imports, as in benchmark_sparse.py. A trivial
module in each trial measures that overhead separately. Compare raw timings
without subtracting the baseline. Run serially on macOS or Linux, for example

    python3 benchmark_moving.py --repeats 3 > moving.csv
"""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys

from benchmark_sparse import measure, module, run
from generate_moving import BITS, BOX, EXAMPLES, HERE, LENGTHS, STEP, WORD, example, extension

IMPORT = 'import TurmiteInterop.MovingReplay'
BASELINE = f'''{IMPORT}
namespace Control
theorem baseline : True := True.intro
end Control
'''


def cases():
    for spec in EXAMPLES:
        word, clock, *_, step = spec
        yield word, clock, step, *example(*spec)
    saved = extension()
    for clock in LENGTHS:
        yield WORD, clock, STEP, BOX, BITS, {t: s for t, s in saved.items() if t <= clock}


def source(word, box, bits, saved, method):
    text, size = module(word, box, bits, saved, method != 'dense')
    header, _, body = text.partition('\n')
    if header != 'import TurmiteInterop.SparseReplay':
        raise ValueError('Unexpected imports in isolated control')
    if method == 'moving':
        original = '  certify (by decide +kernel)'
        if body.count(original) != len(saved):
            raise ValueError('Unexpected segment proof format')
        body = body.replace(original, '  MovingReplay.certify (by decide +kernel)')
    return IMPORT+'\n'+body, size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats', type=int, default=1)
    parser.add_argument('--start-trial', type=int, default=1,
                        help='first trial index for resuming with rotated order')
    args = parser.parse_args()
    if args.repeats < 1 or args.start_trial < 1:
        parser.error('use positive repeats and trial indices')
    if sys.platform not in ('darwin', 'linux'):
        parser.error('peak RSS measurement needs macOS or Linux')
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    run(HERE, 'lake', 'build', 'TurmiteInterop.MovingReplay', stdout=sys.stderr)
    lean_path = run(HERE, 'lake', 'env', 'printenv', 'LEAN_PATH', stdout=subprocess.PIPE).stdout.strip()
    toolchain = Path(run(HERE, 'lake', 'env', 'printenv', 'LEAN_SYSROOT',
                         stdout=subprocess.PIPE).stdout.strip())/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('trial word clock segment checkpoints west south width height bits encoding '
                    'literal_bytes source_bytes olean_bytes check_s check_rss_bytes '
                    'replay_s replay_rss_bytes'.split())
    methods = ('dense', 'sparse', 'moving')
    for trial in range(args.start_trial, args.start_trial + args.repeats):
        stats = measure(toolchain, lean_path, BASELINE)
        writer.writerow((trial, '', 0, 0, 0, 0, 0, 0, 0, 0, 'baseline', 0,
                         len(BASELINE.encode()), *stats))
        sys.stdout.flush()
        shift = (trial-1) % len(methods)
        for word, clock, step, box, bits, saved in cases():
            for method in methods[shift:] + methods[:shift]:
                text, size = source(word, box, bits, saved, method)
                stats = measure(toolchain, lean_path, text)
                writer.writerow((trial, word, clock, step, len(saved), *box, bits, method,
                                 size, len(text.encode()), *stats))
                sys.stdout.flush()


if __name__ == '__main__':
    main()
