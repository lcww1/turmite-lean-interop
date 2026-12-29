"""Propose certificates for the additional panels through lag 1124."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_726 import trace, matches, share
from generate_sparse import snapshot, walk

BOX = (-56,-40,96,96)
BITS, STEP, STOP = 4, 256, 16384


def selected():
    return [r for r in inventory() if 876 < int(r['period']) <= 1124]


def inputs():
    args = selected(), 'Frontier1124', 'AtlasFrontier.Short.Through1124', 'generate_1124.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876),691)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,1124,donors())
    yield from line_proofs(rows,1124)
    with (HERE/'frontier1124-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier1124/Bounds.lean',windows(rows,bounds,1124)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
