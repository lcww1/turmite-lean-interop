"""Verify the 1,048,576-move control and all three frame changes."""
import argparse
from collections import Counter
from dataclasses import replace
from itertools import pairwise

from generate_mega import MEGA, checkpoints, generated
from generate_octa import BITS, HERE
from verify_octa import audit, check_inputs, compare_walk, isolation, sources as prior_sources
from verify_sparse import run

FRAMES = ((-56,-56,112,128),(-72,-56,128,128),(-72,-56,144,128),(-72,-72,144,144))
CROSSINGS = ((778501,-57,-12,3),(806463,56,25,1),(1046450,-5,-57,2))


def check_plan():
    """Exercise the same grid and cadence constraints used for Octa."""
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(exits=()),
        dict(exits=MEGA.exits[::-1]), dict(exits=(*MEGA.exits[:2],MEGA.stop)),
        dict(exits=(MEGA.start,*MEGA.exits[1:])), dict(margins=MEGA.margins[:-1]),
        dict(landings=MEGA.landings[:-1]), dict(exits=(MEGA.exits[0],*MEGA.exits[:2])),
        dict(initial=(-56,-56,111,128)), dict(compact=(-62,-72,128,0)),
        dict(margins=((1,1,0,0),*MEGA.margins[1:])),
    )
    for changes in bad_plans:
        try:
            replace(MEGA,**changes)
        except ValueError:
            continue
        raise ValueError('Accepted malformed proof plan '+str(changes))
    lengths = Counter(b-a for a,b in pairwise(MEGA.times))
    if lengths!={512:1021,261:1,251:1,63:1,449:1,434:1,78:1}:
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 1,027 interval lengths.', flush=True)


def sources():
    check_plan()
    if (MEGA.start,MEGA.step,MEGA.block,MEGA.stop,BITS,MEGA.boxes,MEGA.compact) != (
            524288,512,16384,1048576,4,FRAMES,(-62,-72,128,144)):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA,checkpoints(),generated,CROSSINGS,1028,35)


def check_snapshots():
    compare_walk(MEGA,FRAMES,CROSSINGS,(22,-38,0),(11963,11221),1032)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args = parser.parse_args()
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega')
    isolation(MEGA)
    audit(MEGA,'zeroStrip_sound empty_margins exact_support')
    check_snapshots()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega')
        print('Fresh replay passed.')
