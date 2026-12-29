"""Check the move-131,072 control, its margins and eight separate block proofs."""
import argparse
import re

from generate_double import (BITS, BLOCK, BOX, ENDS, HERE, NS, SETTINGS, START, STEP,
                             STOP, WORD, checkpoints, generated, snapshot, tiles)
from verify_continue import sources as prefix_sources
from verify_sparse import check_axioms, run

TIMES = range(START, STOP+1, STEP)


def sources():
    """Rebuild proposals in memory and compare their tile data independently."""
    prefix_sources()
    if (START, STEP, BLOCK, STOP, BITS, BOX) != (65536, 256, 8192, 131072, 4, (-40,-40,80,80)):
        raise ValueError('Changed continuation parameters')
    saved = checkpoints()
    data = []
    for path,text in generated(saved):
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
        if path.stem.startswith('Block'):
            imports = re.findall(r'^import (.+)$',text,re.M)
            if imports != ['Double.Shared']:
                raise ValueError('The block depends on another proof block '+path.stem)
        data.extend(re.findall(r'^def (?:at\d+|tile\d+At\d+) : (?:Snapshot|Nat) := (.*)$',
                               text,re.M))
    for path in (HERE/'Double.lean', *(HERE/'Double').rglob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))

    # The exact enlarged seed is included so the first block can also stand alone.
    values = [v for t in TIMES for v in tiles(saved[t][1]).values()]
    packed = [int(s,16) for expr in data for s in re.findall(r'\b0x[0-9a-f]+',expr) if int(s,16)]
    if sorted(packed) != sorted(set(values)):
        raise ValueError('Every nonzero tile value must occur as a literal exactly once')
    shared = sum(len(expr.encode()) for expr in data)
    full = sum(len(snapshot(BOX,BITS,*saved[t],True).encode()) for t in TIMES)
    if shared >= full:
        raise ValueError('No reduction from sharing tile data')
    print(f'{len(TIMES)} states including the enlarged seed, {len(values)} occupied tile slots, '
          f'{len(packed)} distinct nonzero literals. Shared data expressions occupy '
          f'{shared} bytes versus {full} for independent literals.', flush=True)


def check_snapshots():
    """Count departures with a rotating unit vector, then compare complete snapshots."""
    x,y,dx,dy = 0,0,0,1
    sides = {(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    visits = {}
    checks = ['import Double', 'open TurmiteInterop TurmiteInterop.SparseReplay', SETTINGS,
              f'example : {NS}.grid = (⟨-40,-40,80,80,4⟩ : Replay.Frame) := by rfl']
    first_south = first_east = None
    for t in range(STOP+1):
        if first_south is None and y < -24:
            first_south = t
        if first_east is None and x >= 24:
            first_east = t
        if t in TIMES:
            pose = (x,y,sides[dx,dy])
            tape = {z:n%len(WORD) for z,n in visits.items() if n%len(WORD)}
            lit = snapshot(BOX,BITS,pose,tape,True)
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
    if any(t is None or not START < t < STOP for t in (first_south,first_east)):
        raise ValueError('Unexpected coverage of the preceding frame')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(checks)+'\n')
    print(f'Matched all {len(TIMES)} snapshots. First position beyond the old south edge at '
          f'{first_south}, east edge at {first_east}. Final support {len(tape)} cells.', flush=True)


def isolation():
    """Check a downstream import without the earlier trajectories or other blocks."""
    excluded = [f'AtlasFrontier.Continue.{WORD}.replay', NS+'.replay',
                *(f'{NS}.block{t}' for t in ENDS[:-1])]
    commands = ['import Lean',f'import Double.Block{STOP}',f'#check {NS}.block{STOP}',
                'run_cmd do', '  let env ← Lean.getEnv']
    for name in excluded:
        commands.append('  if env.contains `'+name+' then throwError "Unexpected import of '+name+'"')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')


def audit():
    targets = {
        'TurmiteInterop.MovingReplay': 'run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier.Continue.'+WORD: 'replay endpoint',
        'AtlasFrontier.Continue.Padding': 'included read_eq decode_eq lift_segment',
        'AtlasFrontier.Double': 'extremes required_bounds required_padding',
        'AtlasFrontier.Double.Tests': 'reject_transfer seam reject_seam reject_final final_pose',
        NS: 'transported continuation replay endpoint resume'+''.join(
            ' block'+str(t) for t in ENDS)+''.join(' part'+str(t) for t in TIMES),
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    check_axioms(HERE,['Double'],names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the full import closure')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build','Double')
    isolation()
    audit()
    check_snapshots()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Double')
        print('Fresh replay passed.')
