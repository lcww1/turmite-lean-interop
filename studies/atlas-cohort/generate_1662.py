"""Propose certificates for the additional panels through lag 1662."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_direct import direct

BOX = (-56,-72,112,128)
BITS, STEP, STOP, STRIDE = 4, 256, 65536, 1024


def selected():
    return [r for r in inventory() if 1296 < int(r['period']) <= 1662]


def inputs():
    args = selected(), 'Frontier1662', 'AtlasFrontier.Short.Through1662', 'generate_1662.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876, 1124, 1296),739)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,1662,donors())
    yield from line_proofs(rows,1662)
    yield from direct(rows,1662,BOX,STOP,STRIDE)
    with (HERE/'frontier1662-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier1662/Bounds.lean',windows(rows,bounds,1662)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
