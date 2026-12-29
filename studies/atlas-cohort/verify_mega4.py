"""Verify 4,194,304 blank moves, all five changes of frame and the compact state."""
import argparse
from collections import Counter
from dataclasses import replace
from itertools import pairwise

from generate_mega4 import MEGA4, checkpoints, generated
from generate_octa import BITS, HERE
from verify_mega2 import sources as prior_sources
from verify_octa import audit, check_inputs, compare_walk, isolation
from verify_sparse import check_axioms, run

FRAMES = ((-88,-72,176,176),(-88,-88,176,192),(-104,-88,192,192),
          (-104,-88,208,192),(-104,-88,208,208),(-104,-104,208,224))
CROSSINGS = ((2207818,-9,-73,2),(2515517,-89,-18,3),(2686879,88,17,1),
             (3438112,8,104,0),(3492374,-17,-89,2))


def check_plan():
    plan = MEGA4
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:-1],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:-1])),
        dict(initial=(-88,-72,175,176)), dict(compact=(-104,-92,208,0)),
        dict(margins=((1,1,0,0),*plan.margins[1:])),
        dict(margins=((-1,2,0,0),*plan.margins[1:])),
    )
    for changes in bad_plans:
        try:
            replace(plan,**changes)
        except ValueError:
            continue
        raise ValueError('Accepted malformed proof plan '+str(changes))
    lengths = Counter(b-a for a,b in pairwise(plan.times))
    if lengths!={512:4091,74:1,438:1,61:1,451:1,415:1,97:1,32:1,480:1,22:1,490:1}:
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 4,101 interval lengths.', flush=True)


def sources():
    check_plan()
    if (MEGA4.start,MEGA4.step,MEGA4.block,MEGA4.stop,BITS,MEGA4.boxes,MEGA4.compact) != (
            2097152,512,16384,4194304,4,FRAMES,(-104,-92,208,208)):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA4,checkpoints(),generated,CROSSINGS,4102,133)


def check_snapshots():
    compare_walk(MEGA4,FRAMES,CROSSINGS,(68,-48,2),(31895,29966),4108)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args = parser.parse_args()
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega4')
    isolation(MEGA4)
    audit(MEGA4,'empty_margins exact_support compact_origins support_count')
    check_axioms(HERE,['Mega4'],['AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length')])
    check_snapshots()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega4')
        print('Fresh replay passed.')
