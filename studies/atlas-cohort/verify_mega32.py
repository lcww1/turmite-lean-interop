"""Check 33,554,432 moves, four sharp exits, support and endpoint representations."""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import islice, pairwise

from generate_mega32 import MEGA32, checkpoints, generated, literal, pack
from generate_octa import BITS, FACES, HERE, SETTINGS, WORD
from generate_sparse import snapshot, trie
from verify_mega24 import sources as prior_sources
from verify_octa import audit, check_inputs, isolation
from verify_sparse import check_axioms, run


FRAMES = ((-200,-184,384,368),(-200,-184,384,384),(-216,-184,400,384),
          (-216,-200,400,400),(-216,-200,416,400))
CROSSINGS = ((28330788,-22,184,0),(30112457,-201,42,3),
             (30600150,-11,-185,2),(31363303,184,-9,1))
COMPACT = FRAMES[-1]


def check_plan():
    plan = MEGA32
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:-1],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:-1])),
        dict(initial=(-200,-184,383,368)), dict(compact=(-216,-200,416,0)),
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
    splits = [292,220,201,311,470,42,231,281]
    if lengths!=Counter({512:16380})+Counter(splits):
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 16,388 interval lengths.',flush=True)


def sources():
    check_plan()
    if (MEGA32.start,MEGA32.step,MEGA32.block,MEGA32.stop,BITS,MEGA32.boxes,MEGA32.compact) != (
            25165824,512,16384,33554432,4,FRAMES,COMPACT):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA32,checkpoints(),generated,CROSSINGS,16389,516,pack=pack,literal=literal)


def snapshot_tests():
    """Compare the Lean snapshots with an unbounded walk using unreduced visit counts.

    The walk never reads a tile. The comparison encoder maintains printable hex
    digits for each tile. Rebuild and cross-check against the cellwise encoder
    at every frame change, every 65,536 moves and the compact endpoint.
    """
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control word')
    ns = MEGA32.ns
    grids = [f'grid{i}' for i in range(len(CROSSINGS))]+['grid','tight']
    for grid,box in zip(grids,(*FRAMES,COMPACT),strict=True):
        fields = ','.join(map(str,(*box,4)))
        yield 'Mega32.Compact', f'example : {ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    x = y = dx = 0
    dy = 1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,tiles,values = {},{},{}
    dirty = set()
    seen = []
    times = set(MEGA32.times)
    frame = FRAMES[0]
    count = 0

    def compare(name,box,rebuild):
        west,south,width,height = box
        if rebuild:
            tiles.clear()
            values.clear()
        changed = set()
        for u,v in (visits if rebuild else dirty):
            i,j = u-west,v-south
            phase = visits[u,v] % len(WORD)
            if not (0<=i<width and 0<=j<height):
                if phase:
                    raise ValueError('Nonzero phase outside frame')
                continue
            k = i//16 + width//16*(j//16)
            changed.add(k)
            if k not in tiles:
                tiles[k] = bytearray(b'0'*256)
            tiles[k][255-(j%16)*16-(i%16)] = b'0123456789abcdef'[phase]
        for k in changed:
            value = int(tiles[k],16)
            if value:
                values[k] = value
            else:
                values.pop(k,None)
        lit = f'⟨({x},{y}),.{FACES[h]},{trie(values)}⟩'
        if rebuild:
            tape = {z:n%16 for z,n in visits.items() if n%16}
            if lit!=snapshot(box,4,(x,y,h),tape,True):
                raise ValueError('Cellwise encoder mismatch at '+name)
        return f'example : {ns}.{name} = {lit} := by decide +kernel'

    for t in range(MEGA32.stop+1):
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError('Unexpected frame exit at '+str(t))
        if t in times:
            h = sides[dx,dy]
            end = MEGA32.ends[bisect_left(MEGA32.ends,t)]
            yield f'Mega32.Block{end}',compare(f'at{t}',frame,outside or t%65536==0)
            count += 1
            if outside:
                seen.append((t,x,y,h))
                frame = FRAMES[len(seen)]
                yield 'Mega32.Shared',compare(f'after{t}',frame,True)
                count += 1
            dirty.clear()
        if t==MEGA32.stop:
            yield 'Mega32.Compact',compare('reduced',COMPACT,True)
            count += 1
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        if t>=MEGA32.start:
            dirty.add((x,y))
        x,y = x+dx,y+dy
    if (tuple(seen),count,(x,y,h),len(visits),sum(n%16!=0 for n in visits.values()))!=(
            CROSSINGS,16394,(-84,-132,2),126289,118165):
        raise ValueError('Unexpected independent replay, exit, endpoint or support')


def check_snapshots(workers=1):
    """Load only the blocks needed by a batch, bounding the number of batches in memory."""
    header = ['open TurmiteInterop TurmiteInterop.SparseReplay',SETTINGS]
    tests = snapshot_tests()

    def check(batch):
        modules,examples = zip(*batch)
        imports = ['import '+m for m in sorted(set(modules))]
        run(HERE,'lake','env','lean','--stdin',input='\n'.join([*imports,*header,*examples])+'\n')

    pending = deque()
    completed = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while batch := list(islice(tests,96)):
            pending.append(pool.submit(check,batch))
            if len(pending)>workers:
                pending.popleft().result()
                completed += 1
                if completed%10==0:
                    print('Checked',completed,'snapshot batches.',flush=True)
        for task in pending:
            task.result()
    print('Matched 16,394 snapshots at 16,389 times and all four exits. '
          '126,289 departure sites, 118,165 nonzero cells at the end.',flush=True)


def declarations():
    isolation(MEGA32)
    audit(MEGA32,'pose Tests.reject_encodings empty_margins exact_support minimum_aligned '
          'compact_origins witness possible placements_mem placements_nodup placements_length '
          'optimal_origins minimum minimal_endpoint support_count strips '+
          ' '.join(f'strip{i}' for i in range(25)))
    names = ['AtlasFrontier.Repack.joinCount',
             'AtlasFrontier.Mega.zeroStrip_sound',
             'AtlasFrontier.Mega2.origin_range',
             *('AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length')),
             *('AtlasFrontier.Balance.'+n for n in ('encodable_iff','fits_decode','bit_width','decode_encode','pruned'))]
    check_axioms(HERE,['Mega32'],names)
    print(f'Passed {len(names)} additional axiom checks for bounds, counting and encoding.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    parser.add_argument('--workers',type=int,default=1,help='parallel Lean snapshot checks')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega32')
    declarations()
    check_snapshots(args.workers)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega32')
        print('Fresh replay passed.')
