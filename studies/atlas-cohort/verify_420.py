"""Verify the 106 new frontier cases, 538 prefix proofs and patch counts."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

from generate_420 import generated, selected, patches
from generate_patch import BOX, BITS, START, STEP, WORD, checkpoints, proof
from generate_sparse import snapshot, walk
from progress import lean_rows
from verify_320 import NAMES as THIRD, PRIOR, SHORT, sources as earlier_sources
from verify_patch import sources as patch_sources
from verify_short import check_cases
from verify_frontier import HERE, CASES, FRONTIER, check_axioms, check_receipt, replay, run

NS = 'AtlasFrontier.Short.Through420'
RECEIPT = HERE/'frontier420-replay.csv'
PROOF = 'Frontier420.Audit'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    patch_sources()
    previous = set(CASES) | set(SHORT) | set(PRIOR) | set(THIRD)
    through = [r['rule'] for r in FRONTIER if int(r['period']) <= 420]
    if len(previous) != 452 or len(through) != 558 or len(set(NAMES)) != 106:
        raise ValueError('Unexpected cohort sizes')
    if [w for w in through if w not in previous] != NAMES or set(through) != previous | set(NAMES):
        raise ValueError('Selection differs from subtraction without outcome filtering')
    for path, digest in [
        (HERE/'frontier420-sources.csv', '15c5b6280894a7e616bb5606f9280fe95913d55b631c4cd5013474d87fd6d418'),
        (RECEIPT, 'e0bbbee4ed49e0a65751c22b268b17e156c60d62ebb156d486e1d57768cac4ef'),
    ]:
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier420-sources.csv', NAMES)
    for path, text in generated():
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    files = [HERE/'Frontier420.lean', HERE/'Frontier420Export.lean', HERE/'Schedule420Export.lean',
             HERE/'PatchExport.lean', HERE.parents[1]/'TurmiteInterop/TileSupport.lean',
             HERE.parents[1]/'TurmiteInterop/PatchDiff.lean']
    for f in [*files, *(HERE/'Frontier420').rglob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Recovered 106 original Atlas cases. Regenerated every proposed witness and patch.')


def audit():
    guide = (HERE.parents[1]/'docs/PatchReplay.md').read_text()
    snippet = guide.split('```lean\n', 1)[1].split('```', 1)[0]
    run(HERE, 'lake','env','lean','--stdin',input=snippet)
    targets = ('census minima distinct totals periods primitive classified flexible '
               'cutoffs finite_check finite_classification exact_rows fits prefixes resume '
               'Extended.proof exact_seeds exact_schedule paired exact_plans horizons batch_horizons '
               'scheduled_bounds resume_plan counts_length values histogram Long.profile '
               'partition disjoint unscheduled split_counts Six.selected Six.offsets Six.six_visits')
    names = [NS+'.'+name for name in targets.split()]
    names.extend('TurmiteInterop.PatchReplay.'+n for n in
                 'check_iff certify valid_iff lookup_unlisted read_unlisted ink_unlisted mem_iff unique chain_sound'.split())
    names.extend('TurmiteInterop.SparseReplay.Board.'+n for n in
                 ('nodup_support','length_support','mem_support'))
    names.extend('AtlasFrontier.Patch.'+WORD+'.'+n for n in ('replay','endpoint','resume'))
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n
                     for n in ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.seed'+w, NS+'.ext'+w])
    names.extend('TurmiteInterop.PatchReplay.'+n for n in
                 ('mem_changedKeys','sorted_changedKeys','valid_diff','lookup_diff','apply_pruned',
                  'apply_diff','diff_apply','check_diff','check_diff_of_run'))
    check_axioms(HERE, [PROOF, 'TurmiteInterop.PatchDiff'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


def cells(state):
    """Group nonzero phases by tile, independently of the packed integer encoding."""
    by_tile = {}
    for (x,y),v in state[1].items():
        if v:
            by_tile.setdefault(((x+24)//16,(y+24)//16), {})[(x,y)] = v
    return by_tile


def check_tiles():
    """Compare every relative checkpoint with an independently packed full snapshot."""
    if (BOX, BITS, START, STEP) != ((-24,-24,48,48), 4, 4096, 256):
        raise ValueError('The checked frame or segmentation changed')
    commands = ['import '+PROOF, 'import TurmiteInterop.PatchDiff',
                'open TurmiteInterop TurmiteInterop.SparseReplay',
                'set_option Elab.async false', 'set_option maxRecDepth 65536',
                'set_option maxHeartbeats 32000000',
                f'example : {NS}.wide = (⟨-24,-24,48,48,4⟩ : Replay.Frame) := by rfl']
    def compare(expr, packed):
        commands.append(f'example : {expr} = {packed} := by decide +kernel')
    # A stored zero and an omitted cell both mean blank. Clearing the last
    # nonzero phase removes its tile even when another tile is occupied.
    if cells((None,{(0,0):0, (17,0):2})) != {(2,1):{(17,0):2}}:
        raise ValueError('Zero or cleared tile counted as occupied')
    stats = []
    full = relative = 0
    for w in NAMES:
        _, saved = walk(w, 1024, 1, 256)
        start = f'(liftTile 1 1 1 {NS}.seed{w}.last)'
        previous = snapshot(BOX, BITS, *saved[256], True)
        compare(start, previous)
        relative += sum(len(lit.encode()) for lit in patches(w))
        old = cells(saved[256])
        for j,t in enumerate((512,768,1024), 1):
            packed = snapshot(BOX, BITS, *saved[t], True)
            compare(f'PatchReplay.finish {start} ({NS}.ext{w}.parts.take {j})', packed)
            compare(f'some (PatchReplay.diff {previous} {packed})', f'{NS}.ext{w}.parts[{j-1}]?')
            previous = packed
            full += len(packed.encode())
            new = cells(saved[t])
            changed = sum(old.get(k)!=new.get(k) for k in old.keys() | new.keys())
            stats.append((w,t,changed,len(new)))
            old = new
    if len({w for w,t,changed,count in stats if changed < count}) != 16:
        raise ValueError('Unexpected number of rules with savings')
    profile = lean_rows('PatchExport.lean')
    if [(r['rule'],int(r['clock']),int(r['changed_tiles']),int(r['occupied_tiles']))
            for r in profile] != stats:
        raise ValueError('Tile counts differ from independent cell grouping')
    print('318 checkpoints, UTF-8 patch and full snapshot bytes', relative, full)
    long_states = checkpoints()
    long_full = 0
    for t,state in long_states.items():
        if t >= START:
            packed = snapshot(BOX, BITS, *state, True)
            compare(f'AtlasFrontier.Patch.{WORD}.at{t}', packed)
            if t > START:
                long_full += len(packed.encode())
                if t % (8 * STEP):
                    compare(f'PatchReplay.diff {previous} {packed}', f'AtlasFrontier.Patch.{WORD}.patch{t}')
            previous = packed
    print('48 continuation checkpoints, mixed and full bytes',
          proof(long_states, START, '(ant band)', anchored=True)[1], long_full)
    run(HERE, 'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched all 360 patches to the Lean differences of consecutive independently packed snapshots.')
    print('Matched all 424 batch snapshots and 49 long-walk snapshots structurally.')


def export():
    rows = lean_rows('Frontier420Export.lean')
    if [r['rule'] for r in rows] != NAMES:
        raise ValueError('Export roster mismatch')
    for row, ref in zip(rows, selected()):
        if any(row[k] != v for k,v in ref.items()):
            raise ValueError('Survey differs for '+ref['rule'])
    check_receipt(rows, RECEIPT)
    schedule = lean_rows('Schedule420Export.lean')
    if [r['rule'] for r in schedule] != SHORT + PRIOR + THIRD + NAMES:
        raise ValueError('Schedule roster mismatch')
    receipts = []
    for path in (HERE/'short-replay.csv', HERE/'frontier256-replay.csv',
                 HERE/'frontier320-replay.csv', RECEIPT):
        with path.open() as f:
            receipts.extend(csv.DictReader(f))
    if [(r['rule'],r['clock']) for r in receipts] != [(r['rule'],r['clock']) for r in schedule]:
        raise ValueError('Schedule clocks differ from receipts')
    expected = dict.fromkeys(SHORT+PRIOR, '256') | dict.fromkeys(THIRD, '512') | dict.fromkeys(NAMES, '1024')
    expected[WORD] = '16384'
    if {r['rule']:r['steps'] for r in schedule} != expected:
        raise ValueError('Changed prefix length')
    print('Matched all nine fields on 106 rows and the 538 proved prefix lengths.')
    print('Visit minima', Counter(r['min_visits'] for r in rows))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', action='store_true', help='rerun the two shortest numerical walks')
    group.add_argument('--all-replays', action='store_true', help='rerun all 232,048,320,063 moves')
    group.add_argument('--tapes', type=Path, help='directory with one saved RULE.tape per word')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake','build', PROOF, 'Frontier.Export', 'TurmiteInterop.PatchDiff')
    audit()
    check_tiles()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows, args.all_replays or bool(args.tapes), RECEIPT, sample, args.tapes)
    if args.fresh:
        # Lean 4.37.1 takes exactly one target per fresh replay.
        for target in (PROOF, 'TurmiteInterop.PatchDiff'):
            run(HERE, 'lake','env','leanchecker','--fresh','--verbose', target)
        print('Fresh replay passed.')
