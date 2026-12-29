"""Propose certificates for the additional panels through lag 876."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_726 import trace, matches, share
from generate_sparse import snapshot, walk

BOX = (-40,-40,80,80)
BITS, STEP, STOP = 4, 256, 8192


def selected():
    return [r for r in inventory() if 726 < int(r['period']) <= 876]


def inputs():
    args = selected(), 'Frontier876', 'AtlasFrontier.Short.Through876', 'generate_876.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726),655)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,876,donors())
    yield from line_proofs(rows,876)
    with (HERE/'frontier876-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier876/Bounds.lean',windows(rows,bounds,876)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
