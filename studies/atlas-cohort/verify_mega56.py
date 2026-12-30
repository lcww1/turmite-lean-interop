"""Check 58,720,256 moves, four sharp exits, support and endpoint representations."""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import islice, pairwise

from generate_mega56 import MEGA56, checkpoints, generated, literal, pack
from generate_octa import BITS, FACES, HERE, SETTINGS, WORD
from generate_sparse import snapshot, trie
from verify_mega48 import sources as prior_sources
from verify_octa import audit, check_inputs, isolation
from verify_sparse import check_axioms, run


FRAMES = ((-264,-232,480,464),(-264,-232,496,464),(-280,-232,512,464),
          (-280,-232,512,480),(-280,-248,512,496))
CROSSINGS = ((52291443,216,-39,1),(54368293,-265,-60,3),
             (56552920,-36,232,0),(58203194,127,-233,2))
COMPACT = (-272,-233,496,480)


def check_plan():
    plan = MEGA56
    bad_plans = (
        dict(step=0), dict(step=3), dict(block=1025), dict(block=0), dict(exits=()),
        dict(exits=plan.exits[::-1]), dict(exits=(*plan.exits[:-1],plan.stop)),
        dict(exits=(plan.start,*plan.exits[1:])), dict(margins=plan.margins[:-1]),
        dict(landings=plan.landings[:-1]), dict(exits=(plan.exits[0],*plan.exits[:-1])),
        dict(initial=(-200,-184,383,368)), dict(compact=(-216,-200,416,0)),
        dict(split=(plan.stop,)),dict(quarter=(plan.start-1,)),
        dict(split=(plan.start+1,)),dict(quarter=plan.split),
        dict(split=(plan.start,plan.start)),dict(step=1),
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
    splits = [883,141,37,987,472,552,58,966]
    if lengths!=Counter({1024:8139,512:66,256:64})+Counter(splits):
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 8,277 interval lengths.',flush=True)


def sources():
    check_plan()
    if (MEGA56.start,MEGA56.step,MEGA56.block,MEGA56.stop,BITS,MEGA56.boxes,MEGA56.compact) != (
            50331648,1024,16384,58720256,4,FRAMES,COMPACT):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA56,checkpoints(),generated,CROSSINGS,8278,516,pack=pack,literal=literal)


def snapshot_tests():
    """Compare the Lean snapshots with an unbounded walk using unreduced visit counts.

    The walk never reads a tile. The comparison encoder maintains printable hex
    digits for each tile. Rebuild and cross-check against the cellwise encoder
    at every frame change, every 65,536 moves and the compact endpoint.
    """
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control word')
    ns = MEGA56.ns
    grids = [f'grid{i}' for i in range(len(CROSSINGS))]+['grid','tight']
    for grid,box in zip(grids,(*FRAMES,COMPACT),strict=True):
        fields = ','.join(map(str,(*box,4)))
        yield 'Mega56.Compact', f'example : {ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    x = y = dx = 0
    dy = 1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,tiles,values = {},{},{}
    dirty = set()
    seen = []
    times = set(MEGA56.times)
    frame = FRAMES[0]
    count = 0
    split,quarter = [],[]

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

    for t in range(MEGA56.stop+1):
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError('Unexpected frame exit at '+str(t))
        if t in times:
            h = sides[dx,dy]
            end = MEGA56.ends[bisect_left(MEGA56.ends,t)]
            yield f'Mega56.Block{end}',compare(f'at{t}',frame,outside or t%65536==0)
            count += 1
            if outside:
                seen.append((t,x,y,h))
                frame = FRAMES[len(seen)]
                yield 'Mega56.Shared',compare(f'after{t}',frame,True)
                count += 1
            dirty.clear()
        if t==MEGA56.stop:
            yield 'Mega56.Compact',compare('reduced',COMPACT,True)
            count += 1
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        if t>=MEGA56.start:
            # The frame origin shifts by entire tiles. The inherited alignment
            # works for counting consecutive departures in one physical tile.
            if t%1024==0:
                recent,loads,same,longest = None,0,0,0
            cell = (x+264)//16,(y+232)//16
            if cell!=recent:
                loads += 1
                same = 0
                recent = cell
            same += 1
            longest = max(longest,same)
            if t%1024==1023:
                if loads>=135 or longest>=550:
                    quarter.append(t-1023)
                elif loads>=125 or longest>=512:
                    split.append(t-1023)
            dirty.add((x,y))
        x,y = x+dx,y+dy
    if (tuple(split),tuple(quarter))!=(MEGA56.split,MEGA56.quarter):
        raise ValueError('Adaptive interval selection disagrees with the independent walk')
    if (tuple(seen),count,(x,y,h),len(visits),sum(n%16!=0 for n in visits.values()))!=(
            CROSSINGS,8283,(38,66,0),183278,171328):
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
    print('Matched 8,283 snapshots at 8,278 times and all four exits. '
          '183,278 departure sites, 171,328 nonzero cells at the end.',flush=True)


def handoff():
    from generate_mega56_handoff import OUTPUT, START, STEP, STOP, generated as terminal
    if (START,STEP,STOP)!=(102367232,1024,102376448) or OUTPUT.read_bytes()!=terminal().encode():
        raise ValueError('Changed terminal proposal')
    names = ['firstEight','last','queries','cutoff','match_all','complete','neighbors','marks',
             'classified',*(f'part{t}' for t in range(START+STEP,STOP+1,STEP))]
    check_axioms(HERE,['Mega56Handoff'],['AtlasFrontier.Mega56Handoff.'+n for n in names])
    print('Matched ten proposed terminal snapshots and audited 18 declarations. '
          'Classification remains conditional on the prefix.',flush=True)


def declarations():
    handoff()
    isolation(MEGA56)
    audit(MEGA56,'pose Tests.reject_encodings empty_margins exact_support minimum_aligned Partial.rejoin '
          'compact_origins witness possible Partial.last Partial.both Partial.piece '
          'Partial.from_blank Partial.pose Partial.no_exit '
          'nested_origins widened_endpoint widened_prefix classified_if_bridge '
          'optimal_origins minimum minimal_endpoint support_count strips '+
          ' '.join(f'strip{i}' for i in range(30)))
    names = [*('TurmiteInterop.ReplayCut.'+n for n in ('succeeds_iff','available','suffix','cut')),
             *('AtlasFrontier.Mega32.'+n for n in ('placements_mem','placements_nodup','placements_length')),
             *(MEGA56.ns+'.rows'+str(i) for i in range(0,496,16)),MEGA56.ns+'.rows',
             'AtlasFrontier.Repack.joinCount','AtlasFrontier.Repack.joinEq','AtlasFrontier.Repack.check',
             'AtlasFrontier.Mega.zeroStrip_sound',
             'AtlasFrontier.Mega2.origin_range',
             *('AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length')),
             *('AtlasFrontier.Balance.'+n for n in ('encodable_iff','fits_decode','bit_width','decode_encode','pruned'))]
    check_axioms(HERE,['Mega56'],names)
    print(f'Passed {len(names)} additional axiom checks for bounds, counting and encoding.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    parser.add_argument('--workers',type=int,default=1,help='parallel Lean snapshot checks')
    parser.add_argument('--handoff-only',action='store_true',help='only verify the conditional entrance test')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    if args.handoff_only:
        run(HERE,'lake','build','Mega56Handoff')
        handoff()
    else:
        prior_sources()
        sources()
        run(HERE,'lake','build','Mega56','Mega56Handoff')
        declarations()
        check_snapshots(args.workers)
    if args.fresh:
        for module in (['Mega56Handoff'] if args.handoff_only else ['Mega56Handoff','Mega56']):
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',module)
        print('Fresh replay passed.')
