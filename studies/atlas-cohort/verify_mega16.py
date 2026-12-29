"""Verify 16,777,216 moves, nine sharp exits, the compact tape and its support."""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import islice, pairwise

from generate_mega16 import MEGA16, checkpoints, generated, literal, pack
from generate_octa import BITS, FACES, HERE, SETTINGS, WORD
from generate_sparse import snapshot, trie
from verify_mega8 import sources as prior_sources
from verify_octa import audit, check_inputs, isolation
from verify_sparse import check_axioms, run


FRAMES = ((-136,-120,256,256),(-136,-120,256,272),(-152,-120,272,272),
          (-152,-120,288,272),(-152,-136,288,288),(-168,-136,304,288),
          (-168,-136,320,288),(-168,-136,320,304),(-168,-152,320,320),
          (-184,-152,336,320))
CROSSINGS = ((8589584,4,136,0),(8895449,-137,28,3),(9090459,120,19,1),
             (9518838,-19,-121,2),(11655661,-153,12,3),(13126051,136,37,1),
             (13420056,-14,152,0),(13606286,-29,-137,2),(16306905,-169,28,3))
COMPACT = (-172,-152,320,320)


def check_plan():
    plan = MEGA16
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:-1],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:-1])),
        dict(initial=(-136,-120,255,256)), dict(compact=(-172,-152,320,0)),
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
    splits = [272,240,473,39,411,101,246,266,493,19,419,93,24,488,398,114,217,295]
    if lengths!=Counter({512:16375})+Counter(splits):
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 16,393 interval lengths.', flush=True)


def sources():
    check_plan()
    if (MEGA16.start,MEGA16.step,MEGA16.block,MEGA16.stop,BITS,MEGA16.boxes,MEGA16.compact) != (
            8388608,512,16384,16777216,4,FRAMES,COMPACT):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA16,checkpoints(),generated,CROSSINGS,16394,521,pack=pack,literal=literal)


def snapshot_tests():
    """Generate full snapshot equalities from a second, unbounded cell-count replay.

    The walk reads only the unbounded dictionary. Between comparisons update
    a byte array for each changed tile. Rebuild all arrays after every frame
    change and every 65,536 moves and compare with the cellwise encoder.
    """
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control word')
    ns = MEGA16.ns
    grids = [f'grid{i}' for i in range(9)]+['grid','tight']
    for grid,box in zip(grids,(*FRAMES,COMPACT),strict=True):
        fields = ','.join(map(str,(*box,4)))
        yield 'Mega16.Compact', f'example : {ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    x = y = dx = 0
    dy = 1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,arrays,values = {},{},{}
    dirty = set()
    seen = []
    times = set(MEGA16.times)
    frame = FRAMES[0]
    count = 0

    def compare(name,box,rebuild):
        west,south,width,height = box
        if rebuild:
            arrays.clear()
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
            if k not in arrays:
                arrays[k] = bytearray(128)
            slot = (j%16)*8+(i%16)//2
            offset = 4*(i%2)
            arrays[k][slot] = (arrays[k][slot] & ~(15<<offset)) | (phase<<offset)
        for k in changed:
            value = int.from_bytes(arrays[k],'little')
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

    for t in range(MEGA16.stop+1):
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError('Unexpected frame exit at '+str(t))
        if t in times:
            h = sides[dx,dy]
            end = MEGA16.ends[bisect_left(MEGA16.ends,t)]
            yield f'Mega16.Block{end}', compare(f'at{t}',frame,outside or t%65536==0)
            count += 1
            if outside:
                seen.append((t,x,y,h))
                frame = FRAMES[len(seen)]
                yield 'Mega16.Shared', compare(f'after{t}',frame,True)
                count += 1
            dirty.clear()
        if t==MEGA16.stop:
            yield 'Mega16.Compact', compare('reduced',COMPACT,True)
            count += 1
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        if t>=MEGA16.start:
            dirty.add((x,y))
        x,y = x+dx,y+dy
    if (tuple(seen),count,(x,y,h),len(visits),sum(n%16!=0 for n in visits.values()))!=(
            CROSSINGS,16404,(-64,-98,0),78667,73577):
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
    print('Matched 16,404 snapshots at 16,394 times and all nine exits. '
          '78,667 departure sites, 73,577 nonzero cells at the end.',flush=True)


def declarations():
    isolation(MEGA16)
    audit(MEGA16,'empty_margins exact_support compact_origins support_count strips '+
          ' '.join(f'strip{i}' for i in range(20)))
    check_axioms(HERE,['Mega16'],['AtlasFrontier.Repack.joinCount','AtlasFrontier.Repack.joinEq',
        'AtlasFrontier.Repack.check',MEGA16.ns+'.rows',
        *(MEGA16.ns+f'.rows{i}' for i in range(0,320,16)),
        *('AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length'))])
    print('Passed 27 additional axiom checks for repacking and counting.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    parser.add_argument('--workers',type=int,default=1,help='parallel Lean snapshot checks')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    prior_sources()
    sources()
    run(HERE,'lake','build','Mega16')
    declarations()
    check_snapshots(args.workers)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Mega16')
        print('Fresh replay passed.')
