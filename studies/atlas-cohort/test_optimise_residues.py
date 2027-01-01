"""Exhaustively price all admissible edge selections on tiny random examples."""
from collections import Counter
from itertools import product
from math import gcd, prod
from random import Random
from unittest import TestCase, main

from optimise_residues import optimise
from plan_residues import key_for


def brute(cells, u, v, filtered):
    d = gcd(u, v)
    g, h = u//d, v//d
    actual = Counter(key_for(u, v, z) for z in cells)
    # Count hull representatives directly, independent of the floor divisions
    # in plan_residues.cost. This is only practical on tiny examples.
    prices = Counter(key_for(u, v, z) for z in
                     product(*(range(min(xs), max(xs)+1) for xs in zip(*cells))))
    proper = [k for k in range(1, d) if d%k == 0]
    needed = [i for i in proper if not any(j != i and j%i == 0 for j in proper)]
    options = []
    for q in needed:
        if filtered and (q*len(cells))%d:
            continue
        choices = set()
        for a in actual:
            for i in range(q, d, q):
                b = key_for(u, v, (a[0]+g*i, a[1]+h*i))
                if (actual[a]-actual[b])%3:
                    choices.add(frozenset([a, b]))
        options.append(choices)
    if not all(options) or prod(map(len, options)) > 100000:
        raise ValueError('Expected a small soluble case')
    return min(sum(prices[z] for z in set().union(*pairs)) for pairs in product(*options))


class Compare(TestCase):
    def test_minimum(self):
        rng = Random(214)
        for d in [2, 4, 6, 8, 12, 18, 24, 30, 42, 60]:
            for g, h in [(1, 0), (0, -1), (1, -1), (-1, 2), (-3, -1)]:
                for i in range(7):
                    cells = [(rng.randint(-8, 8), rng.randint(-12, 12)) for _ in range(i+1)]
                    cells.extend([(0, 0)]*rng.randint(0, 5))
                    u, v = d*g, d*h
                    for use in [False, True]:
                        with self.subTest(cells=cells, drift=(u, v), use_length=use):
                            self.assertEqual(brute(cells, u, v, use), optimise('LLR', cells, u, v, use)[0])


if __name__ == '__main__':
    main()
