"""Check 25,165,824 moves, six sharp exits, support and endpoint representations."""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import islice, pairwise

from generate_mega24 import MEGA24, checkpoints, generated, literal, pack
from generate_octa import BITS, FACES, HERE, SETTINGS, WORD
from generate_sparse import snapshot, trie
from verify_mega16 import sources as prior_sources
from verify_octa import audit, check_inputs, isolation
from verify_sparse import check_axioms, run


FRAMES = ((-184,-152,336,320),(-184,-168,336,336),(-200,-168,352,336),
          (-200,-168,368,336),(-200,-168,368,352),(-200,-184,368,368),
          (-200,-184,384,368))
CROSSINGS = ((17084446,-27,-153,2),(18930233,-185,-82,3),(19879167,152,-17,1),
             (20611688,46,168,0),(23236170,-15,-169,2),(24534847,168,99,1))
COMPACT = (-193,-170,368,352)


def check_plan():
    plan = MEGA24
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:-1],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:-1])),
        dict(initial=(-184,-152,335,320)), dict(compact=(-193,-170,368,0)),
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
    splits = [30,482,57,455,255,257,104,408,74,438,319,193]
    if lengths!=Counter({512:16378})+Counter(splits):
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 16,390 interval lengths.',flush=True)


def sources():
    check_plan()
    if (MEGA24.start,MEGA24.step,MEGA24.block,MEGA24.stop,BITS,MEGA24.boxes,MEGA24.compact) != (
            16777216,512,16384,25165824,4,FRAMES,COMPACT):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA24,checkpoints(),generated,CROSSINGS,16391,518,pack=pack,literal=literal)


def snapshot_tests():
    """Compare the Lean snapshots with an unbounded walk using unreduced visit counts.

    The walk never reads a tile. The comparison encoder maintains printable hex
    digits for each tile. Rebuild and cross-check against the cellwise encoder
    at every frame change, every 65,536 moves and the compact endpoint.
    """
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control word')
    ns = MEGA24.ns
    grids = [f'grid{i}' for i in range(6)]+['grid','tight']
    for grid,box in zip(grids,(*FRAMES,COMPACT),strict=True):
        fields = ','.join(map(str,(*box,4)))
        yield 'Mega24.Compact', f'example : {ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    x = y = dx = 0
    dy = 1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,tiles,values = {},{},{}
    dirty = set()
    seen = []
    times = set(MEGA24.times)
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

    for t in range(MEGA24.stop+1):
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError('Unexpected frame exit at '+str(t))
        if t in times:
            h = sides[dx,dy]
            end = MEGA24.ends[bisect_left(MEGA24.ends,t)]
            yield f'Mega24.Block{end}',compare(f'at{t}',frame,outside or t%65536==0)
            count += 1
            if outside:
                seen.append((t,x,y,h))
                frame = FRAMES[len(seen)]
                yield 'Mega24.Shared',compare(f'after{t}',frame,True)
                count += 1
            dirty.clear()
        if t==MEGA24.stop:
            yield 'Mega24.Compact',compare('reduced',COMPACT,True)
            count += 1
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        if t>=MEGA24.start:
            dirty.add((x,y))
        x,y = x+dx,y+dy
    if (tuple(seen),count,(x,y,h),len(visits),sum(n%16!=0 for n in visits.values()))!=(
            CROSSINGS,16398,(-16,-24,0),102547,96135):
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
    print('Matched 16,398 snapshots at 16,391 times and all six exits. '
          '102,547 departure sites, 96,135 nonzero cells at the end.',flush=True)


def declarations():
    isolation(MEGA24)
    audit(MEGA24,'pose Tests.reject_encodings empty_margins exact_support minimum_aligned compact_origins witness possible '
          'optimal_origins minimum support_count strips '+' '.join(f'strip{i}' for i in range(22)))
    names = ['AtlasFrontier.Repack.joinCount','AtlasFrontier.Repack.joinEq',
             'AtlasFrontier.Repack.check',MEGA24.ns+'.rows',
             *(MEGA24.ns+f'.rows{i}' for i in range(0,368,16)),
             *('AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length')),
             *('AtlasFrontier.Balance.'+n for n in ('encodable_iff','fits_decode','bit_width'))]
    check_axioms(HERE,['Mega24'],names)
    print(f'Passed {len(names)} additional axiom checks for repacking, counting and encoding.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    parser.add_argument('--workers',type=int,default=1,help='parallel Lean snapshot checks')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega24')
    declarations()
    check_snapshots(args.workers)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega24')
        print('Fresh replay passed.')
