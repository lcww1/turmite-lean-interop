"""Audit two complete blank replays and the exact costs of their residue comparisons."""
import argparse
from collections import Counter, defaultdict
import csv
from math import gcd
from pathlib import Path
import subprocess
import sys

import benchmark_by_length
import generate_by_length as gen
from verify_short2500wide import atlas_check, runs

HERE = Path(__file__).resolve().parent
TABLE = HERE / 'by-length.csv'
sys.path.insert(0, str(HERE.parents[1] / 'scripts'))
from audit import check_axioms, run


def read(name):
    with (HERE / name).open() as f:
        return list(csv.DictReader(f))


def regenerate():
    files = set(gen.OUT.glob('Period*.lean')) | {gen.OUT / f'{w}.lean' for w in gen.RULES.values()}
    count = 0
    for p in gen.CASES:
        for name, body in gen.sources(p):
            path = gen.OUT / f'{name}.lean'
            if path.read_bytes() != body.encode():
                raise ValueError(f'Generated file differs: {path}')
            files.remove(path)
            count += 1
    if files or count != 696:
        raise ValueError(f'Unexpected replay modules: {files}')
    print(f'Matched {count} generated modules')


def groups(w, t, p, d, start, end, path, box):
    """Use horizontal residue and transverse coordinate, independently of driftKey."""
    dx, dy = int(d.real), int(d.imag)
    span = gcd(dx, dy)
    step = d / span

    def key(z):
        return int(z.real) % abs(dx), int(z.real) * dy - int(z.imag) * dx

    cells = defaultdict(list)
    west, south, east, north = box
    for x in range(west, east + 1):
        for y in range(south, north + 1):
            cells[key(complex(x, y))].append(complex(x, y))
    counts = Counter(map(key, path))
    occupied = set(path)

    def inspect(z):
        group = key(z)
        points = cells[group]
        a = sum(start.get(v, 0) for v in points)
        b = sum(end.get(v, 0) for v in points)
        if (b-a) % len(w) != counts[group] % len(w):
            raise ValueError(f'Incorrect class residue at {z}')
        return counts[group] % len(w)

    def price(probe_file, use_mass):
        tests = [q for q in read(probe_file) if q['rule'] == w]
        seen, offsets = set(), []
        for q in tests:
            n, gx, gy, k, x, y, u, v = map(int, list(q.values())[1:])
            if n != span or complex(gx, gy) != step or u % len(w) == v % len(w):
                raise ValueError(f'Invalid count probe {q}')
            z = complex(x, y)
            if (inspect(z), inspect(z + k*step)) != (u, v):
                raise ValueError(f'Numerical count residue mismatch {q}')
            offsets.append(k)
            seen.update((key(z), key(z + k*step)))
        for h in range(1, span):
            if span % h or (use_mass and h*p % span):
                continue
            if not any(k % h == 0 for k in offsets):
                raise ValueError(f'Missing comparison for {h}')
        lengths = [len(cells[k]) for k in seen]
        return len(tests), len(seen), sum(lengths), max(lengths), seen

    def check_cost(file, expected):
        records = [r for r in read(file) if r['rule'] == w]
        if len(records) != 1 or list(map(int, list(records[0].values())[1:])) != expected:
            raise ValueError(f'Wrong costs in {file}')

    pairs, labels, old, largest, _ = price('spatial-probes20.csv', False)
    check_cost('spatial-cost20.csv', [t+p, p, pairs, labels, old, largest, 2*old])
    npairs, _, cheap, _, _ = price('spatial-probes18.csv', False)
    check_cost('spatial-cost18.csv', [t+p, p, npairs, old, cheap, 2*cheap])
    reduced, _, chosen, _, selected = price('spatial-length-probes.csv', True)
    check_cost('spatial-length18.csv', [p, span, npairs, reduced, chosen, 2*chosen])

    # One half shift must be distinguished. Its nonzero side is occupied. Search
    # all such edges in the quotient to cross-check the independent Lean minimum.
    half = span//2
    if span % 2 or p % 2 or reduced != 1:
        raise ValueError('Expected one remaining maximal divisor')
    lower = min(len(cells[key(z)]) + len(cells[key(z + half*step)]) for z in occupied
                if counts[key(z)] % len(w) != counts[key(z + half*step)] % len(w))
    if chosen != lower or chosen != {22280: 2, 780: 6}[p]:
        raise ValueError('Wrong minimum cost')
    if p == 22280:
        for k in (14, 21, 28):
            if any(not cells[key(z + k*step)] for z in occupied):
                raise ValueError(f'An occupied class shifts outside the hull at {k}')
        if cheap != 3:
            raise ValueError('Wrong pairwise minimum')
    elif cheap != chosen:
        raise ValueError('The westward pairwise minimum is unchanged')

    singleton = complex(*gen.SINGLETONS[p])
    if counts[key(singleton)] != 1:
        raise ValueError('Missing exact singleton')

    def phases(n):
        size = min(n, len(w))
        return [i for i in range(len(w)) if (w+w)[i:i+size] == w[:size]]

    threshold = next(i for i in range(1, len(w)+1) if phases(i) == [0])
    tests = {22280: (21, 14, 18), 780: (4,)}[p]
    if threshold != {22280: 3, 780: 5}[p] or any(
            not any(k % j == 0 for k in tests) for j in range(1, span) if span % j == 0):
        raise ValueError('Wrong forced-site tests')
    extra = set()
    for k in tests:
        v = singleton + k*step
        if inspect(v) < threshold:
            raise ValueError('Residue does not force phase zero')
        extra.add(key(v))
    nmore = sum(len(cells[k]) for k in extra)
    if selected & extra or nmore != {22280: 3, 780: 4}[p]:
        raise ValueError('Wrong additional cost')

    for feature in (int, phases, lambda n: n >= threshold):
        least = next(k for k in range(1, span+1) if all(
            feature(counts[key(z)]) == feature(counts[key(z+k*step)]) for z in occupied))
        if least != span:
            raise ValueError('Unexpected strict period reduction')
    print(f'  Cells {old}, {cheap}, {chosen} (minimum), plus {nmore} for forced sites')
    return min(counts.values()), len(counts)


def audit(r):
    """Use one complex coordinate per cell and compare two cycles after onset."""
    w = r['rule']
    t, p, dx, dy = (int(r[k]) for k in ('T', 'p', 'dx', 'dy'))
    a = gen.CASES[p][1]
    d = complex(dx, dy)
    if w in (w+w)[1:-1] or not dx:
        raise ValueError('Unexpected rule or direction')
    board, states, path = {}, [], []
    z, h = 0j, 1j
    failures = [None] * 3
    for i in range(t + 2*p):
        phase = board.get(z, 0)
        if i == t:
            start = board.copy()
        if i == t+p:
            end = board.copy()
        if a-1 <= i < t+p:
            states.append((z, h, phase))
        if t <= i < t+p:
            path.append(z)
        if i >= a-1+p:
            q, heading, old = states[i-p-a+1]
            if q+d != z:
                failures[:] = [i-p] * 3
            elif heading != h:
                failures[1:] = [i-p] * 2
            elif old != phase:
                failures[2] = i-p
        board[z] = (phase + 1) % len(w)
        h *= 1j if w[phase] == 'L' else -1j
        z += h
    if failures != [a-1, a, t-1]:
        raise ValueError(f'Unexpected last mismatches {failures}')
    for k in range(2, gcd(p, dx, dy) + 1):
        if p % k == dx % k == dy % k == 0 and k * (path[p//k] - path[0]) == d:
            raise ValueError('Missing displacement obstruction')
    windows = list(runs(path, d))
    x, y, east, north = windows[0][2]
    print(f'{w}, {t+p} moves in the proposed replay, {p} extra numerical moves')
    minimum, nclasses = groups(w, t, p, d, start, end, path, windows[0][2])
    alt = next(i for i in range(1, len(w)) if (w+w)[i:i+minimum] == w[:minimum])
    prev, face = states[t-a][0], states[t-a+1][1]
    envelope = (min(x, x+dx), min(y, y+dy), max(east, east+dx), max(north, north+dy))

    def inside(point, panel):
        u, v, right, top = panel
        return u <= point.real <= right and v <= point.imag <= top

    def possible(c, lo, hi, step):
        return (step < 0 or lo <= c) and (step > 0 or c <= hi)

    disagreements = {z for z in start.keys() | {u-d for u in end}
                     if start.get(z, 0) != end.get(z+d, 0)
                     and possible(z.real, x, east, dx) and possible(z.imag, y, north, dy)}
    if len(disagreements) != int(r['quadrant_conflicts']) or any(
            not inside(z, envelope) for z in disagreements):
        raise ValueError('Unexpected conflict inventory')
    failed = []
    for lo, hi, box in windows:
        if any(inside(z, box) for z in disagreements):
            failed.extend(range(lo, hi))
        for z in disagreements:
            z -= d
            while inside(z, envelope):
                if inside(z, box):
                    raise ValueError('Unexpected delayed conflict')
                z -= d
    wait = len(failed)
    if failed != list(range(wait)) or r['failures'] != f'{t}-{t+wait-1}' or r['gaps'] != '0':
        raise ValueError('Failed rectangle schedule')
    print(f'  {nclasses} occupied classes, {len(windows)} hull runs, {wait} failed starts')
    return list(map(str, [w, w, 1, p, dx, dy, minimum, alt, 'flexible', t, a, a+1, t+wait,
                          wait, len(windows), 1+2*(abs(dx)+abs(dy)), int(prev.real), int(prev.imag),
                          {1j: 'N', 1: 'E', -1j: 'S', -1: 'W'}[face], int((d/face).real),
                          x, y, east-x+1, north-y+1, str(inside(prev, windows[0][2])).lower()]))


def names():
    checks = ['measure', 'Checked.seen', 'Checked.required', 'Checked.cost_three', 'diagonal_charge',
              'diagonal_limit', 'west_limit', 'Pairwise.feasible', 'Pairwise.diagonal',
              'Feasible.diagonal', 'Feasible.west', 'roster', 'passes', 'spatial', 'exact_levels',
              gen.RULES[22280]+'.away', gen.RULES[22280]+'.clear_corners']
    for w in gen.RULES.values():
        checks.extend(w+'.'+name for name in (
            'summary', 'coverage', 'steps', 'jumps', 'rolling', 'clear', 'delays', 'allStrips',
            'boundary', 'conflicts', 'excludes', 'evidence', 'entry', 'readings', 'optimal',
            'spectrum', 'count_period', 'levels', 'no_count_drop', 'costs', 'original_count',
            'cheaper_count', 'pairwise_optimal'))
        checks.extend(f'{w}.{mode}.{name}' for mode in benchmark_by_length.MODES
                      for name in ('probes', 'from_probes'))
    core = ['TurmiteInterop.Itinerary.Residue.' + name for name in
            ('grouped', 'difference', 'from_boards', 'least', 'count_period',
             'mass', 'count_period_of_mass')]
    adapters = ['AtlasFrontier.Sample418.' + name for name in
                ('by_trials', 'sufficient', 'shorter')]
    reused = ['AtlasFrontier.Grouped.' + name for name in
              ('residue', 'recover', 'multiplicity', 'fixed_mono', 'no_reduction')]
    return core + reused + adapters + ['AtlasFrontier.ByLength.' + name for name in checks]


def verify(args):
    rows = read(TABLE)
    if [r['rule'] for r in rows] != list(gen.RULES.values()):
        raise ValueError('Unexpected roster')
    if args.atlas:
        atlas_check(rows, args.atlas)
    regenerate()
    plan = {r['rule']: r for r in read('gap-scan.csv')}
    for r in rows:
        if audit(plan[r['rule']]) != list(r.values()):
            raise ValueError(f"Incorrect export for {r['rule']}")
    benchmark_by_length.audit(benchmark_by_length.DEFAULT)
    if args.numerical:
        return
    run(HERE, 'lake', 'build', 'ByLength', 'ByLength.Compare', 'Short16.Emit')
    result = run(HERE, 'lake', 'env', 'lean', '--run', 'ByLengthExport.lean',
                 stdout=subprocess.PIPE)
    if result.stdout != TABLE.read_text():
        raise ValueError('Lean export differs from by-length.csv')
    check_axioms(HERE, ['ByLength.Compare'], names())
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'ByLength.Compare')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned Atlas data/highways.csv')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--numerical', action='store_true', help='omit Lean build and axiom checks')
    options.add_argument('--fresh', action='store_true', help='recheck the entire import closure')
    verify(parser.parse_args())
