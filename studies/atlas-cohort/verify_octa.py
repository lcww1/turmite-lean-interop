"""Verify the 524,288-move control and four staged changes of frame."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import re

from generate_octa import (BITS, HERE, OCTA, SETTINGS, WORD, checkpoints, generated,
                           snapshot, tiles)
from verify_quad import sources as prefix_sources
from verify_sparse import check_axioms, run

# Physical rectangles and landings are checked independently of the padding proposals.
FRAMES = ((-40,-40,80,96),(-56,-40,96,96),(-56,-40,112,96),
          (-56,-40,112,112),(-56,-56,112,128))
CROSSINGS = ((287741,-41,10,3),(355199,40,9,1),(401040,-22,56,0),(451510,-1,-41,2))


def sources():
    """Regenerate proposed states and count inherited and new tile literals."""
    prefix_sources()
    if (OCTA.start,OCTA.step,OCTA.block,OCTA.stop,BITS,OCTA.boxes,OCTA.compact) != (
            262144,256,8192,524288,4,FRAMES,(-50,-46,96,112)):
        raise ValueError('Changed continuation parameters')
    check_inputs(OCTA,checkpoints(),generated,CROSSINGS,1029,36)


def check_inputs(plan,saved,generate,crossings,time_count,block_count,*,pack=tiles,literal=snapshot):
    if (len(plan.times)!=time_count or len(plan.ends)!=block_count or set(plan.exits)-set(plan.ends)
            or plan.exits!=tuple(e[0] for e in crossings)):
        raise ValueError('Missing exit split')
    data, paths = [], set()
    for path,text in generate(saved):
        paths.add(path)
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
        if path.stem.startswith('Block'):
            if re.findall(r'^import (.+)$',text,re.M) != [plan.name+'.Shared']:
                raise ValueError('The block depends on another proof block '+path.stem)
        data.extend(re.findall(r'^def (?:at\d+|after\d+|tile\d+At\d+) : (?:Snapshot|Nat) := (.*)$',
                               text,re.M))
    # Repack is the handwritten soundness lemma. Compact has a separate
    # final state with a shifted tile origin, excluded from the block totals.
    if plan.name=='Octa':
        paths.add(HERE/'Octa/Repack.lean')
    if paths != set((HERE/plan.name).rglob('*.lean')):
        raise ValueError('Unexpected generated file set')
    for path in (HERE/(plan.name+'.lean'), *paths):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    initial = pack(plan.initial,saved[plan.start][1])
    boards = [(t,plan.frame_at(t)) for t in plan.times[1:]]+[(t,plan.frame_at(t+1)) for t in plan.exits]
    values = [v for t,box in boards for v in pack(box,saved[t][1]).values()]
    packed = [int(s,16) for expr in data for s in re.findall(r'\b0x[0-9a-f]+',expr) if int(s,16)]
    inherited = [initial[int(m[1])] for expr in data
                 if (m := re.fullmatch(rf'at{plan.start}\.board\.lookup (\d+)',expr))]
    if (sorted(packed) != sorted(set(values)-set(initial.values())) or
            sorted(inherited) != sorted(set(values) & set(initial.values()))):
        raise ValueError('Tiles must be imported or supplied exactly once')
    shared = sum(len(expr.encode()) for expr in data)
    full = sum(len(literal(box,BITS,*saved[t],True).encode()) for t,box in boards)
    if shared >= full:
        raise ValueError('No reduction from sharing tile data')
    print(f'{len(boards)} new snapshots with {len(values)} occupied tile slots, '
          f'{len(packed)} new literals and {len(inherited)} inherited values. '
          f'Shared data expressions occupy {shared} bytes versus {full} for independent literals.',
          flush=True)


def check_snapshots():
    compare_walk(OCTA,FRAMES,CROSSINGS,(10,18,2),(7680,7202),1034)


def compare_walk(plan,boxes,crossings,expected_pose,cell_counts,snapshot_count,*,workers=1):
    """Rotate a direction vector and use unreduced visit counts, starting from blank."""
    x,y,dx,dy = 0,0,0,1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits = {}
    header = ['import '+plan.name,'open TurmiteInterop TurmiteInterop.SparseReplay',SETTINGS]
    checks = []
    grids = [f'grid{i}' for i in range(len(boxes)-1)]+['grid','tight']
    for grid,box in zip(grids,(*boxes,plan.compact),strict=True):
        fields = ','.join(map(str,(*box,BITS)))
        checks.append(f'example : {plan.ns}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl')
    frames = iter(boxes)
    frame = next(frames)
    times = set(plan.times)
    exits = []
    def compare(name,box):
        lit = snapshot(box,BITS,pose,tape,True)
        checks.append(f'example : {plan.ns}.{name} = {lit} := by decide +kernel')
    for t in range(plan.stop+1):
        west,south,width,height = frame
        outside = not (west<=x<west+width and south<=y<south+height)
        if outside and t not in times:
            raise ValueError(f'Unexpected frame exit at {t}')
        if t in times:
            pose = (x,y,sides[dx,dy])
            tape = {z:n%len(WORD) for z,n in visits.items() if n%len(WORD)}
            compare(f'at{t}',frame)
            if outside:
                exits.append((t,*pose))
                frame = next(frames)
                compare(f'after{t}',frame)
        if t==plan.stop:
            compare('reduced',plan.compact)
            break
        n = visits.get((x,y),0)
        if WORD[n%len(WORD)]=='L':
            dx,dy = -dy,dx
        else:
            dx,dy = dy,-dx
        visits[x,y] = n+1
        x,y = x+dx,y+dy
    if tuple(exits)!=crossings or pose!=expected_pose:
        raise ValueError('Unexpected frame crossing or endpoint')
    if (len(visits),len(tape))!=cell_counts:
        raise ValueError('Unexpected visited or occupied cell count')
    count = len(checks)-len(boxes)-1
    if count!=snapshot_count:
        raise ValueError('Wrong number of snapshot comparisons')
    def verify_batch(start):
        run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+checks[start:start+96])+'\n')
    # Each Lean process imports the built module in read-only mode.
    # Preserve the serial default on small hosts and propagate every failure.
    offsets = range(0,len(checks),96)
    if workers==1:
        for start in offsets:
            verify_batch(start)
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for i,_ in enumerate(pool.map(verify_batch,offsets),1):
                print(f'Checked snapshot batch {i} of {len(offsets)}.',flush=True)
    print(f'Matched {count} snapshots at {len(times)} times and all {len(exits)} frame exits. '
          f'{len(visits)} departure sites and {len(tape)} nonzero cells at the end.', flush=True)


def isolation(plan=OCTA):
    """The final proof block can be imported without the earlier proof blocks."""
    excluded = [f'AtlasFrontier.{plan.prior}.{WORD}.replay',plan.ns+'.replay',
                *(f'{plan.ns}.block{t}' for t in plan.ends[:-1])]
    commands = ['import Lean',f'import {plan.name}.Block{plan.stop}',f'#check {plan.ns}.block{plan.stop}']
    # Bound the depth of Lean's do notation independently of the number of blocks.
    for i,name in enumerate(excluded):
        if i%48==0:
            commands.extend(['run_cmd do','  let env ← Lean.getEnv'])
        commands.append('  if env.contains `'+name+' then throwError "Unexpected import of '+name+'"')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')


def audit(plan=OCTA,extra='required_padding'):
    root = 'AtlasFrontier.'+plan.name
    targets = {
        'TurmiteInterop.MovingReplay': 'run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier.'+plan.prior+'.'+WORD: 'replay endpoint',
        'AtlasFrontier.Continue.Padding': 'included read_eq decode_eq lift_segment',
        'AtlasFrontier.Octa': 'Repack.decode_eq horizon',
        root+'.Tests': 'crossings reject_transfers reject_split reject_final reject_repack final_pose',
        plan.ns: f'replay endpoint resume repacked same_state continuation{len(plan.exits)}'+
            ''.join(f' continuation{i} prior{i} first_exit{i} transported{i} lifted{i}'
                    for i in range(len(plan.exits)))+
            ''.join(' block'+str(t) for t in plan.ends)+''.join(' part'+str(t) for t in plan.times[1:]),
    }
    targets[root] = (targets.get(root,'')+' exact_horizons extremes required_bounds minimum_size '
                     'minimum_padding tight_endpoint minimum_tiled '+extra)
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    check_axioms(HERE,[plan.name],names)
    print(f'Passed {len(names)} axiom checks.',flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build','Octa')
    isolation()
    audit()
    check_snapshots()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Octa')
        print('Fresh replay passed.')
