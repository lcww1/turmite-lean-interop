"""Validate recorded three-trial comparisons and reproduce the report tables."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median

from benchmark_320 import METHODS, module, crossing_words
from benchmark_moving import cases, source, BASELINE

HERE = Path(__file__).resolve().parent


def controls():
    yield 'Baseline', 'baseline', BASELINE, 0
    for word, clock, step, box, bits, saved in cases():
        for method in METHODS:
            yield str(clock), method, *source(word, box, bits, saved, method)


def segments(crossings):
    include = crossing_words() if crossings else None
    for method in ('baseline', *METHODS):
        label = 'Baseline' if method == 'baseline' else ('7' if crossings else '135')
        yield label, method, *module(method, include)


def check(rows, expected):
    """Rebuild the timed inputs in memory. Timings are measurements only."""
    sizes = {(case, method):(lit,len(text.encode())) for case,method,text,lit in expected}
    by_case = defaultdict(list)
    order = defaultdict(list)
    for r in rows:
        trial = int(r['trial'])
        if trial not in (1, 2, 3):
            raise ValueError('Expected trials 1, 2 and 3')
        key = (r['case'], r['encoding'])
        if (int(r['literal_bytes']),int(r['source_bytes'])) != sizes[key]:
            raise ValueError('Different source size for '+str(key))
        if any(float(r[k]) <= 0 for k in ('check_s','check_rss_bytes','replay_s','replay_rss_bytes','olean_bytes')):
            raise ValueError('Nonpositive measurement')
        by_case[key].append(r)
        order[trial, r['case']].append(r['encoding'])
    if set(by_case) != set(sizes):
        raise ValueError('Missing test cases')
    for (case, method), rs in by_case.items():
        if [int(r['trial']) for r in rs] != [1,2,3] or len({r['olean_bytes'] for r in rs}) != 1:
            raise ValueError('Inconsistent trials or compiled sizes')
        for i in range(3):
            expected_order = ('baseline',) if method == 'baseline' else METHODS[i:] + METHODS[:i]
            if tuple(order[i+1,case]) != expected_order:
                raise ValueError('Order differs from the prescribed rotation')
    return by_case


def formatted(rs, field):
    vs = [float(r[field]) for r in rs]
    return f'{median(vs):.2f} ({min(vs):.2f}–{max(vs):.2f})'


def table(path, label=None):
    with path.open() as stream:
        rows = list(csv.DictReader(stream))
    for r in rows:
        r['case'] = 'Baseline' if r['encoding']=='baseline' else label or r['clock']
    groups = check(rows, controls() if label is None else segments(label=='7'))
    print('| Moves or rows | Method | Literal B | Compiled B | Compile s | Replay s | Peak MiB |')
    print('| ---: | --- | ---: | ---: | ---: | ---: | ---: |')
    for (case,method), rs in groups.items():
        rss = [median(int(r[k]) for r in rs)/2**20 for k in ('check_rss_bytes','replay_rss_bytes')]
        print(f"| {case} | {method} | {int(rs[0]['literal_bytes']):,} | {int(rs[0]['olean_bytes']):,} | "
              f"{formatted(rs,'check_s')} | {formatted(rs,'replay_s')} | {rss[0]:.1f} / {rss[1]:.1f} |")
    print()


if __name__ == '__main__':
    table(HERE/'moving-benchmark.csv')
    table(HERE/'moving-batch.csv', '135')
    table(HERE/'moving-crossings.csv', '7')
