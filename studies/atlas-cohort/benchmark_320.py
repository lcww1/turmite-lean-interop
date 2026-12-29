"""Measure moves 257–512 on all 135 new records with three Lean checkers.

Each independent Control module rechecks the same 135 segments, without
importing study proofs. The two tiled methods share every literal. Only the
segment verifier changes. The study separately certifies the starting tapes.
"""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys

from benchmark_moving import IMPORT, BASELINE, measure, run
from generate_320 import HERE, selected
from generate_sparse import SETTINGS, snapshot, walk

BOX = (-24,-24,48,48)
METHODS = ('dense', 'sparse', 'moving')


def crossing_words():
    """Compute the seven cross-tile cases independently from departure positions."""
    result = set()
    for row in selected():
        word = row['rule']
        _, saved = walk(word, 512, 1, 1)
        keys = {((saved[t][0][0]+24)//16, (saved[t][0][1]+24)//16) for t in range(256,512)}
        if len(keys) > 1:
            result.add(word)
    if len(result) != 7:
        raise ValueError('Unexpected number of cross-tile cases')
    return result


def module(method, include=None):
    if method == 'baseline':
        return BASELINE, 0
    tiled = method != 'dense'
    api = 'SparseReplay' if tiled else 'Replay'
    segment = 'Segment grid' if tiled else 'grid.Segment'
    checker = {'dense':'Frame.certify', 'sparse':'certify', 'moving':'MovingReplay.certify'}[method]
    text = f'''{IMPORT}
namespace Control
open TurmiteInterop TurmiteInterop.{api}
{SETTINGS}
def grid : Replay.Frame := ⟨-24,-24,48,48,4⟩
'''
    size = 0
    for row in selected():
        word = row['rule']
        if include is not None and word not in include:
            continue
        _, saves = walk(word,512,1,256)
        turns = ','.join('.left' if t=='L' else '.right' for t in word)
        a, b = (snapshot(BOX,4,*saves[t],tiled) for t in (256,512))
        size += len(a.encode()) + len(b.encode())
        text += f'''
namespace {word}
def rule : Word := ⟨[{turns}],by decide⟩
def first : Snapshot := {a}
def last : Snapshot := {b}
theorem checked : {segment} rule first last 256 :=
  {checker} (by decide +kernel)
end {word}
'''
    return text+'end Control\n', size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--start-trial', type=int, default=1)
    parser.add_argument('--crossings-only', action='store_true',
                        help='measure only the seven walks that change tile')
    args = parser.parse_args()
    include = crossing_words() if args.crossings_only else None
    if args.repeats < 1 or args.start_trial < 1 or sys.platform not in ('darwin','linux'):
        parser.error('use positive trial counts on macOS or Linux')
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    run(HERE, 'lake','build','TurmiteInterop.MovingReplay',stdout=sys.stderr)
    def env(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    path, tools = env('LEAN_PATH'), Path(env('LEAN_SYSROOT'))/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('trial encoding literal_bytes source_bytes olean_bytes check_s '
                    'check_rss_bytes replay_s replay_rss_bytes'.split())
    for trial in range(args.start_trial, args.start_trial + args.repeats):
        i = (trial-1)%3
        for method in ('baseline',) + METHODS[i:] + METHODS[:i]:
            source, size = module(method, include)
            stats = measure(tools, path, source)
            writer.writerow((trial, method, size, len(source.encode()), *stats))
            sys.stdout.flush()


if __name__ == '__main__':
    main()
