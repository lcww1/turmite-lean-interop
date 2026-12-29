"""Recreate witness sizes, validate the recorded trials and print Markdown."""
from collections import defaultdict
import csv
from math import isfinite
from statistics import median

from benchmark_patch import BASELINE, LENGTHS, checkpoints, source
from generate_patch import BITS, BOX, HERE, STEP, WORD

# Trial one included a separate exploratory run with no full checkpoints.
ORDERS = {1: ('dense','moving','patch','anchored'),
          2: ('moving','anchored','dense'), 3: ('anchored','dense','moving')}


def collect(path):
    saved = checkpoints()
    sizes = {(0,'baseline'): (0, len(BASELINE.encode()))}
    for n in LENGTHS:
        for method in ORDERS[1]:
            src, size = source({t:s for t,s in saved.items() if t<=n}, method)
            sizes[n,method] = size, len(src.encode())
    trials, order = defaultdict(list), defaultdict(list)
    with path.open() as f:
        for r in csv.DictReader(f):
            t, n, method = int(r['trial']), int(r['clock']), r['encoding']
            if (int(r['literal_bytes']), int(r['source_bytes'])) != sizes[n,method]:
                raise ValueError(f'Different source size for {n}, {method}')
            cfg = tuple(int(r[k]) for k in 'segment checkpoints west south width height bits'.split())
            if (cfg, r['word']) != (((STEP, n//STEP, *BOX, BITS), WORD) if n else ((0,)*7, '')):
                raise ValueError('Unexpected replay frame, step or word')
            for k in 'check_s replay_s check_rss_bytes replay_rss_bytes olean_bytes'.split():
                if not isfinite(float(r[k])) or float(r[k]) <= 0:
                    raise ValueError('Invalid measurement '+k)
            order[t,n].append(method)
            trials[n,method].append(r)
    for t, methods in ORDERS.items():
        if order[t,0] != ['baseline'] or any(tuple(order[t,n]) != methods for n in LENGTHS):
            raise ValueError(f'Unexpected method order within trial {t}')
    for n,method in sizes:
        rows = trials[n,method]
        if [int(r['trial']) for r in rows] != ([1] if method == 'patch' else [1,2,3]):
            raise ValueError(f'Missing or repeated trial for {n}, {method}')
        if len({r['olean_bytes'] for r in rows}) != 1:
            raise ValueError('Compiled size varied between trials')
    return trials


def seconds(rows, name):
    xs = [float(r[name]) for r in rows]
    if len(xs)==1:
        return f'{xs[0]:.2f}'
    return f'{median(xs):.2f} ({min(xs):.2f}–{max(xs):.2f})'


def table(trials, methods, baseline=False):
    print('| Moves | Format | Literal B | Source B | Compiled B | Compile s | Replay s | Peak MiB |')
    print('| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |')
    for n in ((0,)+LENGTHS if baseline else LENGTHS):
        for method in (methods if n else ('baseline',)):
            rows = trials[n,method]
            sizes = [int(rows[0][k]) for k in ('literal_bytes','source_bytes','olean_bytes')]
            rss = [median(int(r[k]) for r in rows)/2**20 for k in ('check_rss_bytes','replay_rss_bytes')]
            print(f'| {n:,} | {method} | {sizes[0]:,} | {sizes[1]:,} | {sizes[2]:,} | '
                  f"{seconds(rows,'check_s')} | {seconds(rows,'replay_s')} | {rss[0]:.1f} / {rss[1]:.1f} |")


if __name__ == '__main__':
    data = collect(HERE/'patch-benchmark.csv')
    table(data, ('dense','moving','anchored'), True)
    print()
    table(data, ('patch',))
