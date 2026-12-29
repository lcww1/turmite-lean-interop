"""Check the 262,144-move control and the exact limit of the preceding frame."""
import argparse
import re

from generate_quad import (BITS, BLOCK, BOX, ENDS, EXIT, HERE, NS, PRIOR_BOX, SETTINGS, START,
                           STEP, STOP, TIMES, WORD, checkpoints, generated, snapshot, tiles)
from verify_double import sources as prefix_sources
from verify_sparse import check_axioms, run


def sources():
    """Regenerate all proposed states and count inherited and new tile literals."""
    prefix_sources()
    if (START, STEP, BLOCK, EXIT, STOP, BITS, BOX) != (
            131072, 256, 8192, 191616, 262144, 4, (-40,-40,80,96)):
        raise ValueError('Changed continuation parameters')
    if len(TIMES) != 514 or len(ENDS) != 17 or EXIT not in ENDS:
        raise ValueError('Missing exit split')
    saved = checkpoints()
    data, paths = [], set()
    for path,text in generated(saved):
        paths.add(path)
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
        if path.stem.startswith('Block'):
            if re.findall(r'^import (.+)$',text,re.M) != ['Quad.Shared']:
                raise ValueError('The block depends on another proof block '+path.stem)
        data.extend(re.findall(r'^def (?:at\d+|tile\d+At\d+) : (?:Snapshot|Nat) := (.*)$',
                               text,re.M))
    if paths != set((HERE/'Quad').rglob('*.lean')):
        raise ValueError('Unexpected generated file set')
    for path in (HERE/'Quad.lean', *paths):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))

    # Compare the new snapshots only. The state at START is imported unchanged.
    initial = tiles(saved[START][1])
    values = [v for t in TIMES[1:] for v in tiles(saved[t][1]).values()]
    packed = [int(s,16) for expr in data for s in re.findall(r'\b0x[0-9a-f]+',expr) if int(s,16)]
    inherited = [initial[int(m[1])] for expr in data
                 if (m := re.fullmatch(r'at131072\.board\.lookup (\d+)',expr))]
    if (sorted(packed) != sorted(set(values)-set(initial.values())) or
            sorted(inherited) != sorted(set(values) & set(initial.values()))):
        raise ValueError('Tiles must be imported or supplied exactly once')
    shared = sum(len(expr.encode()) for expr in data)
    full = sum(len(snapshot(BOX,BITS,*saved[t],True).encode()) for t in TIMES[1:])
    if shared >= full:
        raise ValueError('No reduction from sharing tile data')
    print(f'{len(TIMES)-1} new states with {len(values)} occupied tile slots, '
          f'{len(packed)} new literals and {len(inherited)} inherited values. '
          f'Shared data expressions occupy {shared} bytes versus {full} for independent literals.',
          flush=True)


def check_snapshots():
    """Recompute the physical trajectory using unreduced counts and a direction vector."""
    x,y,dx,dy = 0,0,0,1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits = {}
    header = ['import Quad','open TurmiteInterop TurmiteInterop.SparseReplay',SETTINGS]
    checks = [f'example : {NS}.oldGrid = (⟨-40,-40,80,80,4⟩ : Replay.Frame) := by rfl',
              f'example : {NS}.grid = (⟨-40,-40,80,96,4⟩ : Replay.Frame) := by rfl']
    times = set(TIMES)
    first_exit = None
    for t in range(STOP+1):
        if first_exit is None and not (-40 <= x < 40 and -40 <= y < 40):
            first_exit = (t,x,y)
        if not (-40 <= x < 40 and -40 <= y < 56):
            raise ValueError('Unexpected departure from the new frame')
        if t in times:
            pose = (x,y,sides[dx,dy])
            tape = {z:n%len(WORD) for z,n in visits.items() if n%len(WORD)}
            lit = snapshot(PRIOR_BOX if t <= EXIT else BOX,BITS,pose,tape,True)
            checks.append(f'example : {NS}.at{t} = {lit} := by decide +kernel')
        if t == STOP:
            break
        n = visits.get((x,y),0)
        if WORD[n%len(WORD)] == 'L':
            dx,dy = -dy,dx
        else:
            dx,dy = dy,-dx
        visits[x,y] = n+1
        x,y = x+dx,y+dy
    if first_exit != (EXIT,-10,40) or pose != (-14,0,0):
        raise ValueError('Unexpected frame crossing or endpoint')
    if (len(visits),len(tape)) != (4588,4345):
        raise ValueError('Unexpected visited or occupied cell count')
    for start in range(0,len(checks),128):
        run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+checks[start:start+128])+'\n')
    print(f'Matched all {len(times)} snapshots. First exit at {first_exit}. '
          f'{len(visits)} departure sites and {len(tape)} nonzero cells at the end.',flush=True)


def isolation():
    """Verify a standalone block import without earlier proofs or the global composition."""
    excluded = [f'AtlasFrontier.Double.{WORD}.replay', NS+'.replay',
                *(f'{NS}.block{t}' for t in ENDS[:-1])]
    commands = ['import Lean',f'import Quad.Block{STOP}',f'#check {NS}.block{STOP}',
                'run_cmd do', '  let env ← Lean.getEnv']
    for name in excluded:
        commands.append('  if env.contains `'+name+' then throwError "Unexpected import of '+name+'"')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')


def audit():
    targets = {
        'TurmiteInterop.MovingReplay': 'run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier.Double.'+WORD: 'replay endpoint',
        'AtlasFrontier.Continue.Padding': 'included read_eq decode_eq lift_segment',
        'AtlasFrontier.Quad': 'exact_horizon no_longer_prefix extremes required_bounds '
                             'minimum_size minimum_tiled required_padding',
        'AtlasFrontier.Quad.Tests': 'crossing reject_transfer reject_split reject_final final_pose',
        NS: 'beforeExit prior first_exit transported lifted continuation replay endpoint resume'+
            ''.join(' block'+str(t) for t in ENDS)+''.join(' part'+str(t) for t in TIMES[1:]),
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    check_axioms(HERE,['Quad'],names)
    print(f'Passed {len(names)} axiom checks.',flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build','Quad')
    isolation()
    audit()
    check_snapshots()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Quad')
        print('Fresh replay passed.')
