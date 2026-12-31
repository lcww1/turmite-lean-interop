"""Time matched, pre-built Mega100 blocks, using the quarter checker's partition.

Run with LEAN_NUM_THREADS=1 lake env python3 -B benchmark_bridge_batches.py.
No build or aggregate verification is performed. Output is JSONL. With --rounds N,
time N groups of up to twelve per quarter, including the end groups first.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
from time import monotonic

from verify_bridge_blocks import EXITS, HERE, NAMESPACE, START, STOP, WORD, partition
from audit import ALLOWED


# Zero-based group index within each quarter, including both frame exits in group 2.
ORDER = (0, 12, 2, 6, 3, 9, 1, 5, 7, 8, 4, 10, 11)


def emit(**fields):
    print(json.dumps(fields, separators=(',',':')), flush=True)


def launch(*args, source=None):
    proc = subprocess.run(args, cwd=HERE, input=source, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f'{args}: {proc.stdout[-2000:]}')
    return proc.stdout


def check(group):
    q, index, rows = group
    mods = [f'Mega100.Block{b}' for _, b, _ in rows]
    names = [f'{NAMESPACE}.block{b}' for _, b, _ in rows]
    text = ''.join(f'import {m}\n' for m in mods)
    text += ''.join(f'#print axioms {n}\n' for n in names)
    text += (f'namespace {NAMESPACE}\nopen TurmiteInterop TurmiteInterop.SparseReplay\n'
             f'open TurmiteLean.Highways.Frontier.{WORD} (band)\nset_option autoImplicit false\n')
    text += ''.join(f'example : {typ} := block{b}\n' for _, b, typ in rows)
    text += f'end {NAMESPACE}\n'
    start = monotonic()
    output = launch('lean', '--stdin', source=text)
    for name in names:
        match = re.search(r"^'" + re.escape(name) +
                          r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                          output, re.M)
        if not match or set((match[1] or '').replace(',', ' ').split()) - ALLOWED:
            raise ValueError(f'Unexpected axiom report for {name}: {output}')
    typed = monotonic()
    replay = launch('leanchecker', '--verbose', *mods)
    if sorted(replay.splitlines()) != sorted('replaying ' + m for m in mods):
        raise ValueError(f'Unexpected replay report: {replay}')
    return dict(quarter=q, group=index, modules=[b for _, b, _ in rows],
                moves=sum(b-a for a,b,_ in rows), types=typed-start, replay=monotonic()-typed)


def time_groups(label, groups, workers):
    start = monotonic()
    results = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for result in pool.map(check, groups):
            emit(phase=label, **result)
            results.append(result)
    emit(phase=label, wall=monotonic()-start, workers=workers,
         moves=sum(g['moves'] for g in results), modules=sum(len(g['modules']) for g in results))


def plan():
    parts = partition()
    first, np, nq, wp, wq, last = [row for part in parts for row in part
                                   if row[0] in (START,*EXITS) or row[1] in (STOP,*EXITS)]
    pilot = [(0, 0, [first, nq]), (0, 1, [wq, np]), (0, 2, [wp, last])]
    stages = [(q, i, p[i*12:i*12+12]) for i in ORDER for q,p in enumerate(parts,1)]
    if sorted(row for _,_,rows in stages for row in rows) != [r for part in parts for r in part]:
        raise ValueError('Inexact quarter partition')
    return pilot, stages


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, choices=range(1,4), default=3)
    parser.add_argument('--rounds', type=int, choices=range(14), default=0)
    parser.add_argument('--no-pilot', action='store_true')
    parser.add_argument('--plan', action='store_true')
    args = parser.parse_args()
    pilot, stages = plan()
    if args.plan:
        for label, groups in [('pilot', pilot), ('sample', stages[:4*args.rounds])]:
            emit(phase=label, modules=sum(len(rows) for _,_,rows in groups),
                 moves=sum(b-a for _,_,rows in groups for a,b,_ in rows))
    else:
        if os.environ.get('LEAN_NUM_THREADS') != '1':
            parser.error('set LEAN_NUM_THREADS=1 for single-threaded workers')
        emit(lean=launch('lean', '--version').strip(), rounds=args.rounds, workers=args.workers)
        if not args.no_pilot:
            time_groups('serial', pilot, 1)
            time_groups('concurrent', pilot, args.workers)
        if args.rounds:
            time_groups('sample', stages[:4*args.rounds], args.workers)
