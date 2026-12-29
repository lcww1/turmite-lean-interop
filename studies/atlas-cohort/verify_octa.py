"""Verify the 524,288-move control and four staged changes of frame."""
import argparse
import re

from generate_octa import (BITS, BLOCK, BOXES, COMPACT, ENDS, EXITS, HERE, NS, SETTINGS,
                           START, STEP, STOP, TIMES, WORD, checkpoints, frame_at, generated,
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
    if (START, STEP, BLOCK, STOP, BITS, BOXES, COMPACT) != (
            262144, 256, 8192, 524288, 4, FRAMES, (-50,-46,96,112)):
        raise ValueError('Changed continuation parameters')
    if (len(TIMES)!=1029 or len(ENDS)!=36 or set(EXITS)-set(ENDS)
            or EXITS!=tuple(e[0] for e in CROSSINGS)):
        raise ValueError('Missing exit split')
    saved = checkpoints()
    data, paths = [], set()
    for path,text in generated(saved):
        paths.add(path)
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
        if path.stem.startswith('Block'):
            if re.findall(r'^import (.+)$',text,re.M) != ['Octa.Shared']:
                raise ValueError('The block depends on another proof block '+path.stem)
        data.extend(re.findall(r'^def (?:at\d+|after\d+|tile\d+At\d+) : (?:Snapshot|Nat) := (.*)$',
                               text,re.M))
    # Repack is the handwritten soundness lemma. Compact has a separate
    # final state with a shifted tile origin, excluded from the block totals.
    paths.add(HERE/'Octa/Repack.lean')
    if paths != set((HERE/'Octa').rglob('*.lean')):
        raise ValueError('Unexpected generated file set')
    for path in (HERE/'Octa.lean', *paths):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    initial = tiles(FRAMES[0],saved[START][1])
    boards = [(t,frame_at(t)) for t in TIMES[1:]]+[(t,frame_at(t+1)) for t in EXITS]
    values = [v for t,box in boards for v in tiles(box,saved[t][1]).values()]
    packed = [int(s,16) for expr in data for s in re.findall(r'\b0x[0-9a-f]+',expr) if int(s,16)]
    inherited = [initial[int(m[1])] for expr in data
                 if (m := re.fullmatch(r'at262144\.board\.lookup (\d+)',expr))]
    if (sorted(packed) != sorted(set(values)-set(initial.values())) or
            sorted(inherited) != sorted(set(values) & set(initial.values()))):
        raise ValueError('Tiles must be imported or supplied exactly once')
    shared = sum(len(expr.encode()) for expr in data)
    full = sum(len(snapshot(box,BITS,*saved[t],True).encode()) for t,box in boards)
    if shared >= full:
        raise ValueError('No reduction from sharing tile data')
    print(f'{len(boards)} new snapshots with {len(values)} occupied tile slots, '
          f'{len(packed)} new literals and {len(inherited)} inherited values. '
          f'Shared data expressions occupy {shared} bytes versus {full} for independent literals.',
          flush=True)


def check_snapshots():
    """Rotate a direction vector and use unreduced visit counts, starting from blank."""
    x,y,dx,dy = 0,0,0,1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits = {}
    header = ['import Octa','open TurmiteInterop TurmiteInterop.SparseReplay',SETTINGS]
    checks = []
    for grid,box in zip(('grid0','grid1','grid2','grid3','grid','tight'),
                        (*FRAMES,COMPACT),strict=True):
        fields = ','.join(map(str,(*box,BITS)))
        checks.append(f'example : {NS}.{grid} = (⟨{fields}⟩ : Replay.Frame) := by rfl')
    frames = iter(FRAMES)
    frame = next(frames)
    times = set(TIMES)
    exits = []
    def compare(name,box):
        lit = snapshot(box,BITS,pose,tape,True)
        checks.append(f'example : {NS}.{name} = {lit} := by decide +kernel')
    for t in range(STOP+1):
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
        if t==STOP:
            compare('reduced',COMPACT)
            break
        n = visits.get((x,y),0)
        if WORD[n%len(WORD)]=='L':
            dx,dy = -dy,dx
        else:
            dx,dy = dy,-dx
        visits[x,y] = n+1
        x,y = x+dx,y+dy
    if tuple(exits)!=CROSSINGS or pose!=(10,18,2):
        raise ValueError('Unexpected frame crossing or endpoint')
    if (len(visits),len(tape))!=(7680,7202):
        raise ValueError('Unexpected visited or occupied cell count')
    count = len(checks)-len(FRAMES)-1
    if count!=1034:
        raise ValueError('Wrong number of snapshot comparisons')
    for start in range(0,len(checks),96):
        run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+checks[start:start+96])+'\n')
    print(f'Matched {count} snapshots at {len(times)} times and all four frame exits. '
          f'{len(visits)} departure sites and {len(tape)} nonzero cells at the end.', flush=True)


def isolation():
    """The final proof block can be imported without the earlier proof blocks."""
    excluded = [f'AtlasFrontier.Quad.{WORD}.replay',NS+'.replay',
                *(f'{NS}.block{t}' for t in ENDS[:-1])]
    commands = ['import Lean',f'import Octa.Block{STOP}',f'#check {NS}.block{STOP}',
                'run_cmd do', '  let env ← Lean.getEnv']
    for name in excluded:
        commands.append('  if env.contains `'+name+' then throwError "Unexpected import of '+name+'"')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')


def audit():
    targets = {
        'TurmiteInterop.MovingReplay': 'run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier.Quad.'+WORD: 'replay endpoint',
        'AtlasFrontier.Continue.Padding': 'included read_eq decode_eq lift_segment',
        'AtlasFrontier.Octa': 'Repack.decode_eq horizon exact_horizons extremes required_bounds '
                              'minimum_size required_padding minimum_padding tight_endpoint minimum_tiled',
        'AtlasFrontier.Octa.Tests': 'crossings reject_transfers reject_split reject_final '
                                    'reject_repack final_pose',
        NS: 'replay endpoint resume repacked same_state continuation4'+
            ''.join(f' continuation{i} prior{i} first_exit{i} transported{i} lifted{i}'
                    for i in range(len(EXITS)))+
            ''.join(' block'+str(t) for t in ENDS)+''.join(' part'+str(t) for t in TIMES[1:]),
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    check_axioms(HERE,['Octa'],names)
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
