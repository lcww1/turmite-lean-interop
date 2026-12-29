"""Time exact tiled certificates and reuse of a checked prefix on macOS or Linux.

A trial builds each timed module in a fresh process and replays its own
declarations with leanchecker. The full and prefix modules start from blank.
A warm module imports that trial's checked Prefix.olean, proves the suffix
and uses the prefix theorem to conclude the full statement. No prefix is
replayed inside the warm time. Each split uses its own matching spacing.

literal_bytes counts UTF-8 snapshot or patch right-hand sides. For shared
tiles this includes all trie references and each supplied tile value once.
source_bytes includes all other declarations, names and proofs as well.

    LEAN_NUM_THREADS=2 python3 benchmark_reuse.py --repeats 3 > reuse.csv
"""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from benchmark_sparse import run, timed
from benchmark_patch import BASELINE, IMPORT
from generate_patch import BITS, BOX, FACES, HERE, SETTINGS, STEP, WORD, changed, checkpoints, tiles, tree
from generate_sparse import snapshot

HALF, END = 8192, 16384
METHODS = ('1', '2', '4', '8', 'shared')
FIELDS = ('trial method stage start end stride segments west south width height bits '
          'literal_bytes source_bytes source_sha256 olean_bytes check_s check_rss_bytes '
          'replay_s replay_rss_bytes').split()


def order(trial):
    """Rotate the five methods. Prefix always immediately precedes warm reuse."""
    yield 'baseline', 'baseline'
    shift = (2*(trial-1)) % len(METHODS)
    for method in METHODS[shift:]+METHODS[:shift]:
        stages = ['full']
        if method in ('1', '4'):
            offset = 1 if trial % 2 else 0
            stages[offset:offset] = ['prefix', 'warm']
        for stage in stages:
            yield method, stage


def source(saved, method, stage):
    if stage == 'baseline':
        return BASELINE, 0
    start = HALF if stage == 'warm' else 0
    end = HALF if stage == 'prefix' else END
    lines = ['import Prefix' if start else IMPORT, 'namespace Control',
             'open TurmiteInterop TurmiteInterop.SparseReplay', SETTINGS]
    if not start:
        turns = ','.join('.left' if c == 'L' else '.right' for c in WORD)
        lines += [f'def rule : Word := ⟨[{turns}],by decide⟩',
                  f'def grid : Replay.Frame := ⟨{",".join(map(str, BOX))},{BITS}⟩']
    if method == 'shared':
        from generate_reuse import proof
        body, size = proof(saved, 0, 'rule')
        return '\n'.join([*lines, '', body, 'end Control', '']), size
    prev = f'at{start}' if start else 'initial'
    board = tiles(saved[start][1]) if start else {}
    parts = []
    size = 0
    for t in range(start+STEP, end+1, STEP):
        pose, tape = saved[t]
        x, y, h = pose
        new = tiles(tape)
        lines.append('')
        if t % (int(method)*STEP) == 0:
            lit = snapshot(BOX, BITS, pose, tape, True)
            checker = 'MovingReplay'
            lines.append(f'def at{t} : Snapshot := {lit}')
        else:
            updates = ','.join(f'({k},{v:#x})' for k, v in changed(board, new))
            lit = f'⟨({x},{y}),.{FACES[h]},[{updates}]⟩'
            checker = 'PatchReplay'
            lines += [f'def patch{t} : PatchReplay.Patch := {lit}',
                      f'def at{t} : Snapshot := PatchReplay.apply {prev} patch{t}']
        lines += [f'theorem part{t} : Segment grid rule {prev} at{t} {STEP} :=',
                  f'  {checker}.certify (by decide +kernel)']
        size += len(lit.encode())
        parts.append(f'part{t}')
        prev, board = f'at{t}', new
    proof_term = tree(parts).replace('Frame.Segment.append', 'Segment.append')
    if start:
        proof_term = f'(Segment.append prefixReplay {proof_term})'
    name = 'prefixReplay' if stage == 'prefix' else 'replay'
    lines += ['', f'theorem {name} : Segment grid rule initial at{end} {end} :=',
              '  '+proof_term, '', 'end Control', '']
    return '\n'.join(lines), size


def inputs(saved, trial, method, stage):
    start = HALF if stage == 'warm' else 0
    end = {'baseline': 0, 'prefix': HALF}.get(stage, END)
    text, literal = source(saved, method, stage)
    raw = text.encode()
    spec = (trial, method, stage, start, end, STEP if end else 0, (end-start)//STEP,
            *(BOX if end else (0,0,0,0)), BITS if end else 0, literal, len(raw), sha256(raw).hexdigest())
    return spec, raw


def measure(path, toolchain, lean_path, stage, raw):
    name = 'Prefix' if stage == 'prefix' else 'Control'
    if stage == 'warm' and not (path/'Prefix.olean').is_file():
        raise ValueError('Missing prefix')
    env = dict(os.environ, LEAN_PATH=str(path)+os.pathsep+lean_path, LEAN_SYSROOT=str(toolchain.parent))
    (path/(name+'.lean')).write_bytes(raw)
    build = timed(path, env, toolchain/'lean', '-o', name+'.olean', name+'.lean')
    replay = timed(path, env, toolchain/'leanchecker', name)
    return (path/(name+'.olean')).stat().st_size, *build, *replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats', type=int, default=1)
    parser.add_argument('--start-trial', type=int, default=1)
    args = parser.parse_args()
    if min(args.repeats, args.start_trial) < 1 or sys.platform not in ('linux','darwin'):
        parser.error('positive trial indices and macOS or Linux required')
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    run(HERE, 'lake', 'build', 'TurmiteInterop.PatchReplay', stdout=sys.stderr)
    lean_path = run(HERE, 'lake', 'env', 'printenv', 'LEAN_PATH', stdout=subprocess.PIPE).stdout.strip()
    toolchain = Path(run(HERE, 'lake', 'env', 'printenv', 'LEAN_SYSROOT',
                         stdout=subprocess.PIPE).stdout.strip())/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(FIELDS)
    saved = checkpoints()
    for trial in range(args.start_trial, args.start_trial+args.repeats):
        with tempfile.TemporaryDirectory(prefix='turmite-reuse-') as folder:
            for method, stage in order(trial):
                # Only the matching prefix and warm module share a directory.
                group = 'split' if stage in ('prefix', 'warm') else stage
                path = Path(folder)/(method+'-'+group)
                if stage != 'warm':
                    path.mkdir()
                spec, raw = inputs(saved, trial, method, stage)
                stats = measure(path, toolchain, lean_path, stage, raw)
                writer.writerow((*spec, *stats))
                sys.stdout.flush()


if __name__ == '__main__':
    main()
