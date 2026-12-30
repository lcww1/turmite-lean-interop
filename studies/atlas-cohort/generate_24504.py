"""Propose certificates for the additional panels through lag 24504."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_direct import direct

BOX = (-88,-88,160,160)
BITS, STEP, STOP, STRIDE = 4, 256, 524288, 1024


def selected():
    return [r for r in inventory() if 12396 < int(r['period']) <= 24504]


def inputs():
    args = selected(), 'Frontier24504', 'AtlasFrontier.Short.Through24504', 'generate_24504.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876, 1124, 1296, 1662, 2060, 3048, 3884, 6668, 12396),808)


def replay_windows(rows,bounds):
    # The resumed proof may write anywhere in the prefix frame.
    x,y,nx,ny = BOX
    padded = {w:(min(l,x),max(r,x+nx-1),min(b,y),max(t,y+ny-1))
              for w,(l,r,b,t) in bounds.items()}
    return windows(rows,padded,24504)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,24504,donors())
    yield from line_proofs(rows,24504)
    yield from direct(rows,24504,BOX,STOP,STRIDE)
    with (HERE/'frontier24504-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier24504/Bounds.lean',replay_windows(rows,bounds)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
