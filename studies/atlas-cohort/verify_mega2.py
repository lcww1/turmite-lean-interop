"""Verify 2,097,152 blank moves, all four changes of frame and the compact state."""
import argparse
from collections import Counter
from dataclasses import replace
from itertools import pairwise

from generate_mega2 import MEGA2, checkpoints, generated
from generate_octa import BITS, HERE
from verify_mega import sources as prior_sources
from verify_octa import audit, check_inputs, compare_walk, isolation
from verify_sparse import run

FRAMES = ((-72,-72,144,144),(-72,-72,144,160),(-72,-72,160,160),
          (-88,-72,176,160),(-88,-72,176,176))
CROSSINGS = ((1237136,16,72,0),(1696591,72,15,1),(1866961,-73,-18,3),(2062568,16,88,0))


def check_plan():
    plan = MEGA2
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:3],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:3])),
        dict(initial=(-72,-72,143,144)), dict(compact=(-76,-72,160,0)),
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
    if lengths!={512:2044,144:1,368:1,335:1,177:1,209:1,303:1,232:1,280:1}:
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 2,052 interval lengths.', flush=True)


def sources():
    check_plan()
    if (MEGA2.start,MEGA2.step,MEGA2.block,MEGA2.stop,BITS,MEGA2.boxes,MEGA2.compact) != (
            1048576,512,16384,2097152,4,FRAMES,(-76,-72,160,176)):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA2,checkpoints(),generated,CROSSINGS,2053,68)


def check_snapshots():
    compare_walk(MEGA2,FRAMES,CROSSINGS,(-2,20,0),(19803,18605),2058)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args = parser.parse_args()
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega2')
    isolation(MEGA2)
    audit(MEGA2,'empty_margins exact_support origin_range compact_origins')
    check_snapshots()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega2')
        print('Fresh replay passed.')
