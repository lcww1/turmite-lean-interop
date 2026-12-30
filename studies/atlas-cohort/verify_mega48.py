"""Check 50,331,648 moves, four sharp exits, support and endpoint representations."""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import islice, pairwise

from generate_mega48 import MEGA48, checkpoints, generated, literal, pack
from generate_octa import BITS, FACES, HERE, SETTINGS, WORD
from generate_sparse import snapshot, trie
from verify_mega40 import sources as prior_sources
from verify_octa import audit, check_inputs, isolation
from verify_sparse import check_axioms, run


FRAMES = ((-232,-216,448,432),(-248,-216,464,432),(-248,-232,464,448),
          (-248,-232,464,464),(-264,-232,480,464))
CROSSINGS = ((42387201,-233,-78,3),(45744242,-71,-217,2),
             (48122856,-6,216,0),(48223425,-249,-56,3))
COMPACT = (-264,-224,480,448)


def check_plan():
    plan = MEGA48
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
    splits = [769,255,114,910,1000,24,193,831]
    if lengths!=Counter({1024:8157,512:50,256:24})+Counter(splits):
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 8,239 interval lengths.',flush=True)


def sources():
    check_plan()
    if (MEGA48.start,MEGA48.step,MEGA48.block,MEGA48.stop,BITS,MEGA48.boxes,MEGA48.compact) != (
            41943040,1024,16384,50331648,4,FRAMES,COMPACT):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA48,checkpoints(),generated,CROSSINGS,8240,516,pack=pack,literal=literal)


def snapshot_tests():
    """Compare the Lean snapshots with an unbounded walk using unreduced visit counts.

    The walk never reads a tile. The comparison encoder maintains printable hex
    digits for each tile. Rebuild and cross-check against the cellwise encoder
    at every frame change, every 65,536 moves and the compact endpoint.
    """
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control word')
    ns = MEGA48.ns
    grids = [f'grid{i}' for i in range(len(CROSSINGS))]+['grid','tight']
    for grid,box in zip(grids,(*FRAMES,COMPACT),strict=True):
        fields = ','.join(map(str,(*box,4)))
        yield 'Mega48.Compact', f'example : {ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    x = y = dx = 0
    dy = 1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,tiles,values = {},{},{}
    dirty = set()
    seen = []
    times = set(MEGA48.times)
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

    for t in range(MEGA48.stop+1):
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError('Unexpected frame exit at '+str(t))
        if t in times:
            h = sides[dx,dy]
            end = MEGA48.ends[bisect_left(MEGA48.ends,t)]
            yield f'Mega48.Block{end}',compare(f'at{t}',frame,outside or t%65536==0)
            count += 1
            if outside:
                seen.append((t,x,y,h))
                frame = FRAMES[len(seen)]
                yield 'Mega48.Shared',compare(f'after{t}',frame,True)
                count += 1
            dirty.clear()
        if t==MEGA48.stop:
            yield 'Mega48.Compact',compare('reduced',COMPACT,True)
            count += 1
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        if t>=MEGA48.start:
            # The frame origin shifts by entire tiles. The inherited alignment
            # works for counting consecutive departures in one physical tile.
            if t%1024==0:
                recent,loads,same,longest = None,0,0,0
            cell = (x+232)//16,(y+216)//16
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
    if (tuple(split),tuple(quarter))!=(MEGA48.split,MEGA48.quarter):
        raise ValueError('Adaptive interval selection disagrees with the independent walk')
    if (tuple(seen),count,(x,y,h),len(visits),sum(n%16!=0 for n in visits.values()))!=(
            CROSSINGS,8245,(24,-34,0),165193,154640):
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
    print('Matched 8,245 snapshots at 8,240 times and all four exits. '
          '165,193 departure sites, 154,640 nonzero cells at the end.',flush=True)


def handoff():
    """Audit the terminal test independently of the large replay."""
    targets = {
        'TurmiteInterop.ReplayCut': 'succeeds_iff available suffix cut',
        'AtlasFrontier': 'resume_from Record.from_blank',
        'AtlasFrontier.Handoff': 'remaining_iff through_cut entry',
        'AtlasFrontier.Handoff.LR': 'start endBlock first_exit horizon matched remainder hit '
            'classified rigid last11 last_remainder recut neighbors marks agrees'+
            ''.join(' part'+str(t) for t in range(1024,9217,1024)),
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    check_axioms(HERE,['Mega48Handoff'],names)
    # Inspect the dependency graph of the actual conclusion. The imported
    # regression fixture also contains earlier proofs and the terminal trie.
    allowed = [f'AtlasFrontier.Sparse.LR.at{t}' for t in range(1024,9217,1024)]
    allowed += ['AtlasFrontier.Verified.LR.'+name for name in
                ('band','grid','window','first','last','evidence','cutoff')]
    script = """
import Lean
import Mega48Handoff
open Lean
run_cmd do
  let env ← getEnv
  let allowed : List Name := [ALLOWED]
  let mut seen := ({} : NameSet)
  let mut todo := [`AtlasFrontier.Handoff.LR.rigid]
  repeat
    let name :: more := todo | break
    todo := more
    if seen.contains name then continue
    seen := seen.insert name
    if (`AtlasFrontier.Sparse.LR).isPrefixOf name ||
        (`AtlasFrontier.Verified.LR).isPrefixOf name then
      unless allowed.any (·.isPrefixOf name) do throwError "Unexpected dependency {name}"
    if let some d := env.find? name then
      todo := d.getUsedConstantsAsSet.toList ++ todo
  for n in allowed do
    unless seen.contains n do throwError "Missing dependency {n}"
"""
    run(HERE,'lake','env','lean','--stdin',input=script.replace('ALLOWED',','.join('`'+n for n in allowed)))
    print(f'Passed {len(names)} handoff axiom checks and the LR dependency audit.',flush=True)


def declarations():
    handoff()
    isolation(MEGA48)
    audit(MEGA48,'pose Tests.reject_encodings empty_margins exact_support minimum_aligned Partial.rejoin '
          'compact_origins witness possible Partial.last Partial.both Partial.piece '
          'Partial.from_blank Partial.pose Partial.no_exit '
          'nested_origins '
          'optimal_origins minimum minimal_endpoint support_count strips '+
          ' '.join(f'strip{i}' for i in range(28)))
    names = [*('TurmiteInterop.ReplayCut.'+n for n in ('succeeds_iff','available','suffix','cut')),
             *('AtlasFrontier.Mega32.'+n for n in ('placements_mem','placements_nodup','placements_length')),
             *(MEGA48.ns+'.rows'+str(i) for i in range(0,464,16)),MEGA48.ns+'.rows',
             'AtlasFrontier.Repack.joinCount','AtlasFrontier.Repack.joinEq','AtlasFrontier.Repack.check',
             'AtlasFrontier.Mega.zeroStrip_sound',
             'AtlasFrontier.Mega2.origin_range',
             *('AtlasFrontier.SnapshotCells.'+n for n in ('mem','distinct','length')),
             *('AtlasFrontier.Balance.'+n for n in ('encodable_iff','fits_decode','bit_width','decode_encode','pruned'))]
    check_axioms(HERE,['Mega48'],names)
    print(f'Passed {len(names)} additional axiom checks for bounds, counting and encoding.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    parser.add_argument('--workers',type=int,default=1,help='parallel Lean snapshot checks')
    parser.add_argument('--handoff-only',action='store_true',help='only verify the small LR entrance test')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    if args.handoff_only:
        run(HERE,'lake','build','Mega48Handoff')
        handoff()
    else:
        prior_sources()
        sources()
        run(HERE,'lake','build','Mega48','Mega48Handoff')
        declarations()
        check_snapshots(args.workers)
    if args.fresh:
        for module in (['Mega48Handoff'] if args.handoff_only else ['Mega48Handoff','Mega48']):
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',module)
        print('Fresh replay passed.')
