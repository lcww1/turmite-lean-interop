"""Propose certificates for the additional panels through lag 2060."""
import csv
from generate_frontier import HERE, inventory
from generate_short import generated as batches
from generate_panels import line_proofs, openings, find_donors
from generate_256 import windows
from generate_direct import direct

BOX = (-72,-72,144,160)
BITS, STEP, STOP, STRIDE = 4, 256, 131072, 1024


def selected():
    return [r for r in inventory() if 1662 < int(r['period']) <= 2060]


def inputs():
    args = selected(), 'Frontier2060', 'AtlasFrontier.Short.Through2060', 'generate_2060.py'
    yield from batches(*args)


def donors():
    return find_donors(selected(),(256, 320, 420, 576, 726, 876, 1124, 1296, 1662),760)


def replay_windows(rows,bounds):
    # The resumed proof may write anywhere in the prefix frame.
    x,y,nx,ny = BOX
    padded = {w:(min(l,x),max(r,x+nx-1),min(b,y),max(t,y+ny-1))
              for w,(l,r,b,t) in bounds.items()}
    return windows(rows,padded,2060)


def generated():
    rows = selected()
    yield from inputs()
    yield from openings(rows,2060,donors())
    yield from line_proofs(rows,2060)
    yield from direct(rows,2060,BOX,STOP,STRIDE)
    with (HERE/'frontier2060-replay.csv').open() as f:
        bounds = {r['rule']:tuple(int(r[k]) for k in ('west','east','south','north'))
                  for r in csv.DictReader(f)}
    yield HERE/'Frontier2060/Bounds.lean',replay_windows(rows,bounds)


if __name__=='__main__':
    for path,text in generated():
        path.write_text(text)
