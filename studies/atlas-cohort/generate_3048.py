"""Propose certificates for the additional panels through lag 3048."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_direct import direct

BOX = (-72,-120,176,208)
BITS, STEP, STOP, STRIDE = 4, 256, 262144, 1024


def selected():
    return [r for r in inventory() if 2060 < int(r['period']) <= 3048]


def inputs():
    args = selected(), 'Frontier3048', 'AtlasFrontier.Short.Through3048', 'generate_3048.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876, 1124, 1296, 1662, 2060),777)


def replay_windows(rows,bounds):
    # The resumed proof may write anywhere in the prefix frame.
    x,y,nx,ny = BOX
    padded = {w:(min(l,x),max(r,x+nx-1),min(b,y),max(t,y+ny-1))
              for w,(l,r,b,t) in bounds.items()}
    return windows(rows,padded,3048)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,3048,donors())
    yield from line_proofs(rows,3048)
    yield from direct(rows,3048,BOX,STOP,STRIDE)
    with (HERE/'frontier3048-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier3048/Bounds.lean',replay_windows(rows,bounds)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
