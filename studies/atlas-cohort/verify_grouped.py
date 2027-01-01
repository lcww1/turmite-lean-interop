"""Reproduce the two from-blank proofs and audit the independent finite replay."""
import argparse
from collections import Counter, defaultdict
import csv
from math import gcd
from pathlib import Path
import subprocess
import sys

import generate_grouped as gen
from verify_short2500wide import atlas_check, runs

HERE = Path(__file__).resolve().parent
TABLE = HERE / 'grouped.csv'
sys.path.insert(0, str(HERE.parents[1] / 'scripts'))
from audit import check_axioms, run


def read(name):
    with (HERE / name).open() as f:
        return list(csv.DictReader(f))


def regenerate():
    found = set(gen.OUT.glob('Period*.lean')) | set(gen.OUT.glob('L*.lean'))
    total = 0
    for p in gen.CASES:
        for name, body in gen.sources(p):
            path = gen.OUT / (name + '.lean')
            if path.read_bytes() != body.encode():
                raise ValueError(f'Generated file differs: {path}')
            found.remove(path)
            total += 1
    if found:
        raise ValueError(f'Unexpected generated files: {found}')
    print(f'Matched {total} generated modules')


def groups(w, t, p, d, start, end, path, box):
    """Group by transverse coordinate and x residue, independently of driftKey."""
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
    seen = set()

    def inspect(z):
        k = key(z)
        if k in seen:
            return counts[k]
        seen.add(k)
        points = cells[k]
        m = sum(start.get(v, 0) for v in points)
        n = sum(end.get(v, 0) for v in points)
        if not points or (n-m) % len(w) != counts[k] % len(w):
            raise ValueError(f'Incorrect class residue at {z}')
        coords = ' '.join(f'({int(q.real)},{int(q.imag)})' for q in points)
        print(f'  {coords}: sums {m} to {n}, residue {(n-m) % len(w)}, numerical count {counts[k]}')
        return counts[k]

    probes = [r for r in read('spatial-probes20.csv') if r['rule'] == w]
    offsets = []
    for r in probes:
        n, gx, gy, k, x, y, u, v = map(int, list(r.values())[1:])
        if n != span or complex(gx, gy) != step or u % len(w) == v % len(w):
            raise ValueError(f'Invalid count probe {r}')
        offsets.append(k)
        site = complex(x, y)
        if (inspect(site), inspect(site + k * step)) != (u, v):
            raise ValueError(f'Numerical count mismatch {r}')
    if any(not any(k % j == 0 for k in offsets) for j in range(1, span) if span % j == 0):
        raise ValueError('Some proper divisors are unchecked')
    cost = next(r for r in read('spatial-cost20.csv') if r['rule'] == w)
    lengths = [len(cells[k]) for k in seen]
    if list(map(int, list(cost.values())[1:])) != [
            t+p, p, len(probes), len(seen), sum(lengths), max(lengths), 2 * sum(lengths)]:
        raise ValueError('Wrong count probe costs')
    print(f'  {sum(lengths)} count-probe cells. Additional forced-site tests follow.')
    single = complex(*gen.SINGLETONS[p])
    if counts[key(single)] != 1:
        raise ValueError('Missing exact singleton')
    forced = next(m for m in range(1, len(w) + 1)
                  if all((w+w)[i:i+m] != w[:m] for i in range(1, len(w))))
    if forced != 5 or any(inspect(single + k * step) % len(w) < forced for k in offsets):
        raise ValueError('Failed forced-site separation')
    if sum(len(cells[k]) for k in seen) != sum(lengths) + 4:
        raise ValueError('Expected four further cells')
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
    checks = ['residue', 'recover', 'multiplicity', 'fixed_mono', 'no_reduction',
              'roster', 'passes', 'spatial', 'exact_levels']
    for w in gen.RULES.values():
        checks.extend(w+'.'+name for name in (
            'summary', 'coverage', 'steps', 'jumps', 'rolling', 'clear', 'delays', 'allStrips',
            'boundary', 'conflicts', 'excludes', 'evidence', 'entry', 'probes', 'from_probes',
            'spectrum', 'count_period', 'levels', 'no_count_drop'))
    core = ['TurmiteInterop.Itinerary.Residue.' + name
            for name in ('grouped', 'difference', 'from_boards', 'least', 'count_period')]
    return core + ['AtlasFrontier.Sample418.by_trials'] + [
        'AtlasFrontier.Grouped.' + name for name in checks]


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
    run(HERE, 'lake', 'build', 'Grouped', 'Short16.Emit')
    result = run(HERE, 'lake', 'env', 'lean', '--run', 'GroupedExport.lean', stdout=subprocess.PIPE)
    if result.stdout != TABLE.read_text():
        raise ValueError('Lean export differs from grouped.csv')
    check_axioms(HERE, ['Grouped'], names())
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Grouped')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='pinned Atlas data/highways.csv')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--numerical', action='store_true', help='omit Lean build and axiom checks')
    options.add_argument('--fresh', action='store_true', help='recheck the entire import closure')
    verify(parser.parse_args())
