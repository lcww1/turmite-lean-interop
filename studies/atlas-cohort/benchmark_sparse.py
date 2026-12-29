"""Time isolated Lean certificate modules serially and emit raw CSV to stdout.

Both encodings import the same library. Neither imports the study or any
precomputed proof of these walks. Each run times a new compiler process
(including kernel checks) and then a new leanchecker process replaying
only that module's declarations against the built library. Process startup
and import overhead are included, as are searches for modules by leanchecker.
RSS uses wait4 per process, in bytes. Checkpoint size counts only the UTF-8
snapshot literals including pose. Source size counts the entire timed module.

Run on macOS or Linux with Python 3.10 or newer. The default uses two Lean
threads unless LEAN_NUM_THREADS is set. For example, from this directory

    python3 benchmark_sparse.py --repeats 3 > timings.csv
    python3 benchmark_sparse.py --repeats 3 --baseline-only > baseline.csv

The separate baseline measures startup, imports and a single trivial proof.
It leaves the word blank and sets all walk and frame fields to zero.
"""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from generate_sparse import EXAMPLES, HERE, SETTINGS, example, segments

sys.path.insert(0, str(HERE.parents[1]/'scripts'))
from audit import run


def module(word, box, bits, saved, sparse):
    turns = ','.join('.left' if c == 'L' else '.right' for c in word)
    proof, size = segments(box, bits, saved, sparse, 'rule')
    return f'''import TurmiteInterop.SparseReplay
namespace Control
open TurmiteInterop TurmiteInterop.{'SparseReplay' if sparse else 'Replay'}
{SETTINGS}
def rule : Word := ⟨[{turns}],by decide⟩
def grid : Replay.Frame := ⟨{','.join(map(str, box))},{bits}⟩

{proof}
end Control
''', size


def timed(directory, env, *args):
    """Use the child's own peak RSS, avoiding cumulative RUSAGE_CHILDREN."""
    with tempfile.TemporaryFile() as log:
        start = time.perf_counter()
        with subprocess.Popen(args, cwd=directory, env=env, stdout=log,
                              stderr=subprocess.STDOUT) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter() - start
        log.seek(0)
        output = log.read().decode()
    if child.returncode or ('--verbose' in args and output.strip() != 'replaying Control'):
        raise RuntimeError(f'Failed {args} with exit {child.returncode}\n{output}')
    rss = usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
    return f'{elapsed:.3f}', rss


def measure(toolchain, lean_path, source):
    with tempfile.TemporaryDirectory(prefix='turmite-check-') as folder:
        path = Path(folder)
        env = dict(os.environ, LEAN_PATH=folder + os.pathsep + lean_path,
                   LEAN_SYSROOT=str(toolchain.parent))
        (path/'Control.lean').write_bytes(source.encode())
        build = timed(path, env, toolchain/'lean', '-o', 'Control.olean', 'Control.lean')
        replay = timed(path, env, toolchain/'leanchecker', '--verbose', 'Control')
        return (path/'Control.olean').stat().st_size, *build, *replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats', type=int, default=1)
    parser.add_argument('--baseline-only', action='store_true',
                        help='measure only the common import and a trivial proof')
    parser.add_argument('--width', type=int, default=128,
                        help='side length of padded square around the origin (default 128)')
    args = parser.parse_args()
    if args.repeats <= 0 or args.width < 64:
        parser.error('use positive repeats and a width of at least 64')
    if sys.platform not in ('darwin', 'linux'):
        parser.error('peak RSS measurement needs macOS or Linux')
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    run(HERE, 'lake', 'build', 'TurmiteInterop.SparseReplay', stdout=sys.stderr)
    lean_path = run(HERE, 'lake', 'env', 'printenv', 'LEAN_PATH', stdout=subprocess.PIPE).stdout.strip()
    toolchain = Path(run(HERE, 'lake', 'env', 'printenv', 'LEAN_SYSROOT',
                         stdout=subprocess.PIPE).stdout.strip())/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('trial word clock segment checkpoints west south width height bits encoding '
                    'literal_bytes source_bytes olean_bytes check_s check_rss_bytes '
                    'replay_s replay_rss_bytes'.split())
    padded = (-(args.width//2), -(args.width//2), args.width, args.width)
    for trial in range(1, args.repeats+1):
        if args.baseline_only:
            text = '''import TurmiteInterop.SparseReplay
namespace Control
theorem baseline : True := True.intro
end Control
'''
            stats = measure(toolchain, lean_path, text)
            writer.writerow((trial, '', 0, 0, 0, 0, 0, 0, 0, 0, 'baseline', 0,
                             len(text.encode()), *stats))
            sys.stdout.flush()
            continue
        for spec in EXAMPLES:
            word, clock, *_, step = spec
            tight, bits, saved = example(*spec)
            for box in (tight, padded):
                for sparse in ((False, True) if trial % 2 else (True, False)):
                    text, size = module(word, box, bits, saved, sparse)
                    stats = measure(toolchain, lean_path, text)
                    writer.writerow((trial, word, clock, step, len(saved), *box, bits,
                                     'sparse' if sparse else 'dense', size,
                                     len(text.encode()), *stats))
                    sys.stdout.flush()


if __name__ == '__main__':
    main()
