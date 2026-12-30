"""Check the final guarded bridge and the blank control through 102,375,435."""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import islice, pairwise

from generate_mega100 import MEGA100, checkpoints, generated, literal, pack
from generate_octa import BITS, FACES, HERE, SETTINGS, WORD
from generate_sparse import snapshot, trie
from verify_mega56 import handoff
from verify_mega88 import sources as prior_sources
from verify_octa import check_inputs, isolation
from verify_sparse import check_axioms, run


FRAMES = ((-312,-280,592,560),(-312,-280,592,576),(-328,-280,608,576))
CROSSINGS = ((92794292,-58,280,0),(95313813,-313,6,3))
WINDOW = (-317,-275,595,557)


def check_plan():
    plan = MEGA100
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
    splits = [436,588,917,107]
    if lengths!=Counter({1024:9802,512:50,256:108})+Counter(splits):
        raise ValueError('Unexpected direct replay intervals')
    print(f'Rejected {len(bad_plans)} malformed plans and checked 9,964 interval lengths.',flush=True)


PROOFS = ('Join', 'Readings', 'Times', 'Region', 'Lags', 'Comparisons', 'Contacts', 'Visits')


def checked_files(saved):
    """Compare generated data byte for byte and include the handwritten proofs in the audit."""
    yield from generated(saved)
    for name in PROOFS:
        path = HERE/'Mega100'/(name+'.lean')
        yield path,path.read_text()


def sources():
    check_plan()
    if (MEGA100.start,MEGA100.step,MEGA100.block,MEGA100.stop,BITS,MEGA100.boxes,MEGA100.compact) != (
            92274688,1024,16384,102367232,4,FRAMES,FRAMES[-1]):
        raise ValueError('Changed continuation parameters')
    check_inputs(MEGA100,checkpoints(),checked_files,CROSSINGS,9965,618,pack=pack,literal=literal)


def snapshot_tests():
    """Compare the Lean snapshots with an unbounded walk using unreduced visit counts.

    The walk never reads a tile. The comparison encoder maintains printable hex
    digits for each tile. Rebuild and cross-check against the cellwise encoder
    at every frame change, every 65,536 moves and the terminal checkpoint.
    """
    if WORD!='LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected control word')
    ns = MEGA100.ns
    grids = [f'grid{i}' for i in range(len(CROSSINGS))]+['grid']
    for grid,box in zip(grids,FRAMES,strict=True):
        fields = ','.join(map(str,(*box,4)))
        yield 'Mega100.Shared', f'example : {ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    fields = ','.join(map(str,(*WINDOW,4)))
    yield 'Mega100.Shared', f'example : AtlasFrontier.Mega88.window88 = (⟨{fields}⟩ : Replay.Frame) := by rfl'
    x = y = dx = 0
    dy = 1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits,tiles,values = {},{},{}
    dirty = set()
    seen = []
    times = set(MEGA100.times)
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

    for t in range(MEGA100.stop+1):
        if t < MEGA100.stop and not (-317 <= x < 278 and -275 <= y < 282):
            raise ValueError('Physical departure outside the terminal window at '+str(t))
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError('Unexpected frame exit at '+str(t))
        if t in times:
            h = sides[dx,dy]
            end = MEGA100.ends[bisect_left(MEGA100.ends,t)]
            yield f'Mega100.Block{end}',compare(f'at{t}',frame,outside or t%65536==0 or t==MEGA100.stop)
            count += 1
            if outside:
                seen.append((t,x,y,h))
                frame = FRAMES[len(seen)]
                yield 'Mega100.Shared',compare(f'after{t}',frame,True)
                count += 1
            dirty.clear()
        if t==MEGA100.stop:
            break
        n = visits.get((x,y),0)
        dx,dy = (-dy,dx) if WORD[n%16]=='L' else (dy,-dx)
        visits[x,y] = n+1
        if t>=MEGA100.start:
            # The frame origin shifts by entire tiles. The inherited alignment
            # works for counting consecutive departures in one physical tile.
            if t%1024==0:
                recent,loads,same,longest = None,0,0,0
            cell = (x+312)//16,(y+280)//16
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
    if (tuple(split),tuple(quarter))!=(MEGA100.split,MEGA100.quarter):
        raise ValueError('Adaptive interval selection disagrees with the independent walk')
    if (tuple(seen),count,(x,y,h),len(visits),sum(n%16!=0 for n in visits.values()))!=(
            CROSSINGS,9967,(-250,-216,0),266227,249011):
        raise ValueError('Unexpected independent replay, exit, endpoint or support')
    check_tail(x,y,h,visits)


def check_tail(x,y,h,visits):
    """Continue the unbounded walk through the handoff and a full late visit-count test."""
    path = {}
    phases = []
    mismatches = []
    for i in range(-8203,1908+208+5304):
        n = visits.get((x,y),0)
        path[i] = x,y,h,n%16
        if i in (0,208,416,624):
            d = 2*(i//208)
            phases.append([visits.get((a-d,b-d),0)%16
                           for b in range(-185,-181) for a in range(-301,-298)])
        visits[x,y] = n+1
        h = (h + (1 if WORD[n%16]=='R' else -1)) % 4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    if phases != [[10,2,5,13,7,7,10,0,1,5,12,0],[9,12,0,10,12,11,9,10,10,7,9,13],
                  *([[9,12,0,10,12,11,9,10,9,7,9,10]]*2)]:
        raise ValueError('Mismatch in the phase-pair table')
    for i in range(-2,1908+5304):
        x,y,h,c = path[i]
        translated = x-2,y-2,h,c
        other = path[i+208]
        if (other==translated)!=(i>=0) or (other[:2]==translated[:2])!=(i>=-1):
            raise ValueError('Position or event discrepancy at '+str(i))
    for i in range(245):
        block = [path[k][:2] for k in range(i,i+208)]
        bounds = (max(x for x,y in block),max(y for x,y in block))
        if not mismatches or mismatches[-1][1:]!=bounds:
            mismatches.append((i,*bounds))
    if mismatches!=[(0,-299,-182),(3,-299,-183),(36,-300,-183),(122,-301,-183),
                    (205,-301,-184),(211,-301,-185),(244,-302,-185)]:
        raise ValueError('Unexpected northeast hull profile')
    keys = [(x-y,x%2) for x,y,_,_ in (path[i] for i in range(208))]
    groups = Counter(keys)
    if ([i for i,k in enumerate(keys) if groups[k]==1]!=[2,8,30,116] or
            max(groups.values())!=16 or path[1907][:2]!=(-317,-207) or
            any(path[i][0]>=-317 for i in range(1908,1908+208))):
        raise ValueError('Unexpected clearance or singleton phase')
    for i in range(1908,1908+208):
        if visits[path[i][:2]]!=groups[keys[i%208]]:
            raise ValueError('Full-history count mismatch at '+str(i))
    print('Matched the terminal handoff, position and event boundaries, hull profile, '
          'phase pairs and a full late block of visit counts.',flush=True)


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
    print('Matched 9,967 snapshots at 9,965 times and both exits. '
          '266,227 departure sites, 249,011 nonzero cells at the end.',flush=True)


def targets():
    """The complete guarded replay, strip checks, classification and exact lag results."""
    root = 'AtlasFrontier.Mega100'
    plan = MEGA100
    groups = {
        'TurmiteInterop.MovingReplay': 'run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'Segment.append Segment.from_blank Segment.resume',
        'TurmiteInterop.ReplayCut': 'succeeds_iff available suffix cut',
        'TurmiteInterop.Itinerary.Plan': 'visit_count unique_iff',
        'AtlasFrontier.Continue.Padding': 'included read_eq decode_eq lift_segment',
        'AtlasFrontier.Octa': 'Repack.decode_eq horizon',
        'AtlasFrontier.Repack': 'joinCount joinEq check',
        'AtlasFrontier.SnapshotCells': 'mem distinct length',
        'AtlasFrontier.Mega88.'+WORD: 'replay endpoint',
        'AtlasFrontier.Mega88': 'physical_bound widened_prefix classified_if_bridge',
        'AtlasFrontier.Mega88.Guarded': 'append extend sound certify',
        'AtlasFrontier.Rectangle': 'region_matches_from_events',
        'AtlasFrontier.LastFailure.Clash': 'frozen free transfer',
        'AtlasFrontier.Translation.Join': 'position_lags pose_lags turn_lags event_lags',
        plan.ns: ('replay endpoint resume continuation2'+
            ''.join(f' continuation{i} prior{i} first_exit{i} transported{i} lifted{i}'
                    for i in range(len(plan.exits)))+
            ''.join(' block'+str(t) for t in plan.ends)+''.join(' part'+str(t) for t in plan.times[1:])),
        root+'.Join': ('rows terminal_eq strips size extremes'+
            ''.join(f' rows{i} strip{i}' for i in range(FRAMES[-1][3]//16))),
        root+'.Times': (
            'markers checked atCut fields entered translated clocks ink frozen '
            'closed sub ahead southwest entry passes region constant_pair '
            'forcing required blocker rectangle_lags starts '
            'samples value_zero initial_table stable lag_table comparisons '
            'recorded extrema cover path_ok faces base_clashes clashes overlaps distinct_sites visible physical totals '
            'table_counts edge block_eq at_base translated_pos west_bound copy escape clear visits '
            'keys_eq class_key count_eq key_degree late'),
        root: ('exact_horizons physical_bound checkpoint prefixProof bridge support_count exact_support '
               'complete entered primitive classified flexible clocks rectangle_lags blocker clashes '
               'overlaps visits late'),
        root+'.Tests': 'crossings reject_transfers reject_split reject_final reject_repack final_pose',
    }
    return [ns+'.'+name for ns,items in groups.items() for name in items.split()]


def declarations():
    # First check the pre-existing conditional handoff in isolation.
    handoff()
    isolation(MEGA100)
    names = targets()
    if len(names)!=len(set(names)):
        raise ValueError('Duplicate declaration in audit')
    check_axioms(HERE,['Mega100'],names)
    print(f'Passed {len(names)} axiom checks including the unconditional blank results.', flush=True)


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
        run(HERE,'lake','build','Mega100','Mega56Handoff')
        declarations()
        check_snapshots(args.workers)
    if args.fresh:
        for module in (['Mega56Handoff'] if args.handoff_only else ['Mega56Handoff','Mega100']):
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',module)
        print('Fresh replay passed.')
