"""Verify 8,388,608 blank moves, all five changes of frame and the compact state."""
import argparse
from collections import Counter
from dataclasses import replace
from itertools import pairwise

from generate_mega8 import MEGA8, checkpoints, generated, literal, pack
from generate_octa import BITS, HERE
from verify_mega4 import sources as prior_sources
from verify_octa import audit, check_inputs, compare_walk, isolation
from verify_sparse import check_axioms, run

FRAMES = ((-104,-104,208,224),(-120,-104,224,224),(-120,-104,224,240),
          (-136,-104,240,240),(-136,-104,256,240),(-136,-120,256,256))
CROSSINGS = ((4280893,-105,-30,3),(5127144,-8,120,0),(6288697,-121,26,3),
             (6415763,104,15,1),(6689230,-13,-105,2))


def check_plan():
    plan = MEGA8
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:-1],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:-1])),
        dict(initial=(-104,-104,207,224)), dict(compact=(-136,-120,256,0)),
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
    if lengths!={512:8187,61:1,451:1,488:1,24:1,313:1,199:1,403:1,109:1,462:1,50:1}:
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 8,197 interval lengths.', flush=True)


def sources():
    check_plan()
    if (MEGA8.start,MEGA8.step,MEGA8.block,MEGA8.stop,BITS,MEGA8.boxes,MEGA8.compact) != (
            4194304,512,16384,8388608,4,FRAMES,(-136,-120,256,256)):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA8,checkpoints(),generated,CROSSINGS,8198,261,pack=pack,literal=literal)


def check_snapshots(workers=1):
    compare_walk(MEGA8,FRAMES,CROSSINGS,(-112,36,2),(49254,46183),8204,workers=workers)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    parser.add_argument('--workers',type=int,default=1,help='parallel Lean snapshot checks')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega8')
    isolation(MEGA8)
    audit(MEGA8,'empty_margins exact_support compact_origins support_count strips '+
          ' '.join(f'strip{i}' for i in range(16)))
    check_axioms(HERE,['Mega8'],['AtlasFrontier.Repack.joinCount',
        *('AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length'))])
    check_snapshots(args.workers)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega8')
        print('Fresh replay passed.')
