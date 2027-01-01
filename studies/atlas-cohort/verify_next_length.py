"""Audit two complete blank replays and the exact costs of their residue comparisons."""
import argparse
from collections import Counter, defaultdict
import csv
from math import gcd
from pathlib import Path
import subprocess
import sys

from datetime import datetime, timezone
from hashlib import sha256
from itertools import permutations, product
import os
import platform
import re
from statistics import median

from benchmark_by_length import COLUMNS, MARK, MODES
import generate_next_length as gen
from verify_short2500wide import atlas_check, runs

HERE = Path(__file__).resolve().parent
TABLE = HERE / 'next-length.csv'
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
    if files or count != 953:
        raise ValueError(f'Unexpected replay modules: {files}')
    print(f'Matched {count} generated modules')


def groups(w, t, p, d, start, end, path, box):
    """Use along-axis residue and transverse coordinate, independently of driftKey."""
    dx, dy = int(d.real), int(d.imag)
    span = gcd(dx, dy)
    step = d / span

    def key(z):
        return (int((z/step).real) % span, int((z/step).imag))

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
            if (inspect(z), inspect(z + k*step)) != (u % len(w), v % len(w)):
                raise ValueError(f'Numerical count residue mismatch {q}')
            if probe_file == 'spatial-probes20.csv' and (
                    counts[key(z)], counts[key(z+k*step)]) != (u, v):
                raise ValueError(f'Original count mismatch {q}')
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

    # Enumerate all useful edges for the maximal surviving divisors.
    # The charge is the union of endpoint classes, including any sharing.
    def maximal(length):
        legal = [i for i in range(1, span) if not span % i and not i*length % span]
        return [i for i in legal if not any(j > i and not j % i for j in legal)]

    def cost(tests):
        return min(sum(len(cells[x]) for x in set().union(*picked))
                   for picked in product(*tests))

    def minimum(length):
        tests = []
        for i in maximal(length):
            pairs = set()
            for z in occupied:
                u = key(z)
                for k in range(i, span, i):
                    v = key(z+k*step)
                    if counts[u] % len(w) != counts[v] % len(w):
                        pairs.add(frozenset((u, v)))
            tests.append(pairs)
        return cost(tests)

    if reduced != 1 or chosen != minimum(p) or chosen != {2632: 6, 1168: 5}[p]:
        raise ValueError('Wrong length-filtered minimum')
    if cheap != minimum(0) or cheap != {2632: 9, 1168: 5}[p]:
        raise ValueError('Incorrect pairwise minimum')

    singleton = complex(*gen.SINGLETONS[p])
    if counts[key(singleton)] != 1:
        raise ValueError('Missing exact singleton')

    def phases(n):
        size = min(n, len(w))
        return [i for i in range(len(w)) if (w+w)[i:i+size] == w[:size]]

    threshold = next(i for i in range(1, len(w)+1) if phases(i) == [0])
    tests = {2632: (6, 4), 1168: (4,)}[p]
    if threshold != {2632: 3, 1168: 6}[p] or any(
            not any(k % j == 0 for k in tests) for j in range(1, span) if span % j == 0):
        raise ValueError('Wrong forced-site tests')
    extra = set()
    for k in tests:
        v = singleton + k*step
        if inspect(v) < threshold:
            raise ValueError('Residue does not force phase zero')
        extra.add(key(v))
    nmore = sum(len(cells[k]) for k in extra)
    if selected & extra or nmore != {2632: 6, 1168: 2}[p]:
        raise ValueError('Wrong additional cost')

    candidates = []
    for z in occupied:
        if counts[key(z)] != 1:
            continue
        shifts = [[{key(z+k*step)} for k in range(i, span, i)
                   if counts[key(z+k*step)] % len(w) >= threshold] for i in maximal(0)]
        if all(shifts):
            candidates.append(cost(shifts))
    if nmore != min(candidates):
        raise ValueError('The anchored collection is not minimal')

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
    if w in (w+w)[1:-1] or not d:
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


def benchmark(output):
    """Time only the two synchronous proof commands, as in benchmark_by_length."""
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    periods = tuple(gen.CASES)
    modules = [f'NextLength.{mode}{p}' for mode in MODES for p in periods]
    subprocess.run(['lake', 'build', *modules], cwd=HERE, env=env, check=True)
    for key in ('PATH', 'LEAN_PATH', 'LEAN_SYSROOT'):
        env[key] = subprocess.check_output(['lake', 'env', 'printenv', key], cwd=HERE,
                                           text=True, env=env).strip()
    version = subprocess.check_output(['lean', '--version'], cwd=HERE, text=True, env=env).strip()
    stats = defaultdict(list)

    def measure(p, mode):
        src = (gen.OUT / f'{mode}{p}.lean').read_text()
        text = 'import Lean.Elab.Command\n' + src
        for anchor in ('theorem probes ', 'theorem from_probes ', 'end AtlasFrontier.NextLength.'):
            if text.count(anchor) != 1 or 'set_option Elab.async false' not in src:
                raise ValueError('Unexpected Lean commands')
            text = text.replace(anchor, MARK + anchor)
        start = datetime.now(timezone.utc).isoformat()
        load = round(os.getloadavg()[0], 2)
        result = subprocess.run(['lean', '-j1', '--stdin'], cwd=HERE, env=env, text=True,
                                input=text, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        marks = re.findall(r'^MARK (\d+) (\d+)$', result.stdout, flags=re.MULTILINE)
        if result.returncode or len(marks) != 3 or result.stdout.count('\n') != 3:
            raise ValueError(result.stdout)
        (a, x), (b, y), (c, z) = [tuple(map(int, row)) for row in marks]
        if not a < b < c or not x < y < z:
            raise ValueError('Invalid time or heartbeat intervals')
        return [p, mode, sha256(src.encode()).hexdigest(), platform.system(), platform.machine(),
                version, start, load, b-a, c-b, c-a, y-x, z-y]

    with output.open('x') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(COLUMNS)
        for p in periods:
            for mode in MODES:
                measure(p, mode)
        for i, methods in enumerate(permutations(MODES), start=1):
            for j, p in enumerate(periods if i % 2 else reversed(periods)):
                for k, mode in enumerate(methods, start=1):
                    row = measure(p, mode)
                    writer.writerow([i, 3*j+k, *row])
                    stream.flush()
                    stats[p, mode].append(row[-3] / 1e6)
    for (p, mode), ms in stats.items():
        print(p, mode, ', '.join(f'{t:.2f}' for t in ms), f'median {median(ms):.2f} ms')


def names():
    checks = ['interval_bound', 'half_cover', 'half_bound', 'Axis.axis_move',
              'Axis.same_key', 'Axis.contains', 'Axis.charge', 'Axis.filtered', 'Axis.unfiltered',
              'Anchor.large', 'Anchor.threshold', 'Anchor.required', 'Anchor.cells',
              'Anchored.levels', 'Anchored.one_test', 'Anchored.two_tests',
              'roster', 'passes', 'spatial', 'exact_levels']
    for w in gen.RULES.values():
        checks.extend(w+'.'+name for name in (
            'summary', 'coverage', 'steps', 'jumps', 'rolling', 'clear', 'delays', 'allStrips',
            'boundary', 'conflicts', 'excludes', 'evidence', 'entry', 'readings', 'optimal',
            'anchored', 'anchor_optimal', 'spectrum', 'count_period', 'levels', 'no_count_drop', 'costs', 'original_count',
            'cheaper_count', 'pairwise_optimal'))
        checks.extend(f'{w}.{mode}.{name}' for mode in MODES
                      for name in ('probes', 'from_probes'))
    core = ['TurmiteInterop.Itinerary.Residue.' + name for name in
            ('grouped', 'difference', 'from_boards', 'least', 'count_period',
             'mass', 'count_period_of_mass')]
    adapters = ['AtlasFrontier.Sample418.' + name for name in
                ('by_trials', 'sufficient', 'shorter')]
    reused = ['AtlasFrontier.Grouped.' + name for name in
              ('residue', 'recover', 'multiplicity', 'fixed_mono', 'no_reduction')]
    reused += ['AtlasFrontier.ByLength.' + name for name in
               ('measure', 'Checked.seen', 'Checked.required', 'Checked.cost_three', 'Pairwise.feasible')]
    return core + reused + adapters + ['AtlasFrontier.NextLength.' + name for name in checks]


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
    if args.numerical:
        return
    run(HERE, 'lake', 'build', 'NextLength', 'NextLength.Compare', 'Short16.Emit')
    result = run(HERE, 'lake', 'env', 'lean', '--run', 'NextLengthExport.lean',
                 stdout=subprocess.PIPE)
    if result.stdout != TABLE.read_text():
        raise ValueError('Lean export differs from next-length.csv')
    check_axioms(HERE, ['NextLength.Compare'], names())
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'NextLength.Compare')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned Atlas data/highways.csv')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--numerical', action='store_true', help='omit Lean build and axiom checks')
    options.add_argument('--fresh', action='store_true', help='recheck the entire import closure')
    options.add_argument('--benchmark', type=Path, metavar='OUTPUT', help='time probes only, new CSV')
    args = parser.parse_args()
    if args.benchmark:
        benchmark(args.benchmark)
    else:
        verify(args)
