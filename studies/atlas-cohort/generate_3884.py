"""Propose certificates for the additional panels through lag 3884."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_direct import direct

BOX = (-136,-88,240,176)
BITS, STEP, STOP, STRIDE = 4, 256, 524288, 1024


def selected():
    return [r for r in inventory() if 3048 < int(r['period']) <= 3884]


def inputs():
    args = selected(), 'Frontier3884', 'AtlasFrontier.Short.Through3884', 'generate_3884.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876, 1124, 1296, 1662, 2060, 3048),790)


def replay_windows(rows,bounds):
    # The resumed proof may write anywhere in the prefix frame.
    x,y,nx,ny = BOX
    padded = {w:(min(l,x),max(r,x+nx-1),min(b,y),max(t,y+ny-1))
              for w,(l,r,b,t) in bounds.items()}
    return windows(rows,padded,3884)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,3884,donors())
    yield from line_proofs(rows,3884)
    yield from direct(rows,3884,BOX,STOP,STRIDE)
    with (HERE/'frontier3884-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier3884/Bounds.lean',replay_windows(rows,bounds)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
