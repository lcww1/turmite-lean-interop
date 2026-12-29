"""Propose certificates for the additional panels through lag 1296."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_direct import direct

BOX = (-56,-56,128,112)
BITS, STEP, STOP, STRIDE = 4, 256, 32768, 1024


def selected():
    return [r for r in inventory() if 1124 < int(r['period']) <= 1296]


def inputs():
    args = selected(), 'Frontier1296', 'AtlasFrontier.Short.Through1296', 'generate_1296.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876, 1124),721)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,1296,donors())
    yield from line_proofs(rows,1296)
    yield from direct(rows,1296,BOX,STOP,STRIDE)
    with (HERE/'frontier1296-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier1296/Bounds.lean',windows(rows,bounds,1296)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
