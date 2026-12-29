"""Compare isolated certificate formats on exactly the same blank walks.

Every 256-step boundary is checked. The first 4096 moves are checked again
here so no timed module imports earlier evidence. The separate retained
study proof uses the existing certified 4096-step prefix instead.
"anchored" emits a full moving snapshot on every eighth boundary and a patch
at each other boundary. "patch" uses only patches and can be much slower.

literal_bytes sums UTF-8 snapshot or patch literals including pose and every
supplied tile key and value. source_bytes includes the surrounding proof
and reconstructed checkpoint definitions too. As in benchmark_sparse.py,
the per-process wait4 measurements include startup and module discovery.
A trivial module is timed separately in each trial. Run on Linux or macOS

    python3 benchmark_patch.py --repeats 3 > patch.csv
"""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys

from benchmark_sparse import measure, run
from benchmark_moving import source as full_source
from generate_patch import BITS, BOX, HERE, LENGTHS, SETTINGS, STEP, WORD, checkpoints, proof

IMPORT = 'import TurmiteInterop.PatchReplay'
BASELINE = f'''{IMPORT}
namespace Control
theorem baseline : True := True.intro
end Control
'''


def source(saved, method):
    if method in ('dense', 'moving'):
        text, size = full_source(WORD, BOX, BITS, saved, method)
        return IMPORT+'\n'+text.split('\n', 1)[1], size
    body, size = proof(saved, 0, 'rule', anchored=method == 'anchored')
    turns = ','.join('.left' if c == 'L' else '.right' for c in WORD)
    return f'''{IMPORT}
namespace Control
open TurmiteInterop TurmiteInterop.SparseReplay
{SETTINGS}
def rule : Word := ⟨[{turns}],by decide⟩
def grid : Replay.Frame := ⟨{','.join(map(str, BOX))},{BITS}⟩

{body}
end Control
''', size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats', type=int, default=1)
    parser.add_argument('--start-trial', type=int, default=1,
                        help='first trial index for resuming with rotated order')
    parser.add_argument('--methods', nargs='+', choices=('dense', 'moving', 'patch', 'anchored'),
                        default=['dense', 'moving', 'anchored'])
    parser.add_argument('--no-baseline', action='store_true', help='append methods to a timed trial')
    args = parser.parse_args()
    if args.repeats < 1 or args.start_trial < 1:
        parser.error('use positive repeats and trial indices')
    if sys.platform not in ('darwin', 'linux'):
        parser.error('peak RSS measurement needs macOS or Linux')
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    run(HERE, 'lake', 'build', 'TurmiteInterop.PatchReplay', stdout=sys.stderr)
    lean_path = run(HERE, 'lake', 'env', 'printenv', 'LEAN_PATH', stdout=subprocess.PIPE).stdout.strip()
    toolchain = Path(run(HERE, 'lake', 'env', 'printenv', 'LEAN_SYSROOT',
                         stdout=subprocess.PIPE).stdout.strip())/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('trial word clock segment checkpoints west south width height bits encoding '
                    'literal_bytes source_bytes olean_bytes check_s check_rss_bytes '
                    'replay_s replay_rss_bytes'.split())
    methods = args.methods
    all_steps = checkpoints()
    for trial in range(args.start_trial, args.start_trial + args.repeats):
        if not args.no_baseline:
            stats = measure(toolchain, lean_path, BASELINE)
            writer.writerow((trial, '', 0, 0, 0, 0, 0, 0, 0, 0, 'baseline', 0,
                             len(BASELINE.encode()), *stats))
            sys.stdout.flush()
        shift = (trial-1) % len(methods)
        for clock in LENGTHS:
            saved = {t: s for t, s in all_steps.items() if t <= clock}
            for method in methods[shift:] + methods[:shift]:
                text, size = source(saved, method)
                stats = measure(toolchain, lean_path, text)
                writer.writerow((trial, WORD, clock, STEP, len(saved), *BOX, BITS, method,
                                 size, len(text.encode()), *stats))
                sys.stdout.flush()


if __name__ == '__main__':
    main()
