"""Check the 135 remaining frontier records through lag 320 and 432 proved prefixes."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

from generate_320 import generated, selected
from generate_sparse import snapshot, walk
from progress import lean_rows
from verify_256 import NAMES as PRIOR, SHORT, sources as previous_sources
from verify_moving import sources as moving_sources
from verify_short import check_cases
from verify_frontier import HERE, CASES, FRONTIER, check_axioms, check_receipt, replay, run

NS = 'AtlasFrontier.Short.Through320'
RECEIPT = HERE/'frontier320-replay.csv'
PROOF = 'Frontier320.Profile'
NAMES = [r['rule'] for r in selected()]


def sources():
    previous_sources()
    moving_sources()
    previous = set(CASES) | set(SHORT) | set(PRIOR)
    through = [r['rule'] for r in FRONTIER if int(r['period']) <= 320]
    if len(previous) != 317 or len(through) != 447 or len(set(NAMES)) != 135:
        raise ValueError('Unexpected cohort sizes')
    if [w for w in through if w not in previous] != NAMES:
        raise ValueError('Selection differs from independent subtraction')
    for path, digest in [
        (HERE/'frontier320-sources.csv', 'af5521848145cdc583b4f6c50b5d7d4f72872a8182f909c7873b5a0f74c572d3'),
        (RECEIPT, 'b60edfb48dc08b210ed0daa0c6b7b6c0266d2db366a691ea0c90fec4246dfc42'),
    ]:
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier320-sources.csv', NAMES)
    for path, text in generated():
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    for f in [*(HERE/'Frontier320').rglob('*.lean'), HERE/'ScheduleExport.lean', HERE/'ProfileExport.lean']:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Recovered 135 original Atlas cases. Regenerated all witnesses and checkpoints.')


def audit():
    guide = (HERE.parents[1]/'docs/MovingReplay.md').read_text()
    snippet = guide.split('```lean\n',1)[1].split('```',1)[0]
    run(HERE, 'lake','env','lean','--stdin', input=snippet)
    targets = ('census minima distinct totals periods primitive classified flexible '
               'cutoffs finite_check finite_classification exact_rows fits prefixes resume '
               'clocks baseline correspondence tiled_prefix Extended.proof exact_seeds '
               'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
               'measured_eq computed profile loads_total')
    names = [NS+'.'+name for name in targets.split()]
    names.extend('AtlasFrontier.'+n for n in ('resume_from','resume_entry','resume_sparse'))
    names.extend('TurmiteInterop.MovingReplay.'+n for n in ('run_eq','check_eq','certify','countLoads_eq','loads_eq'))
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n
                     for n in ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.seed'+w, NS+'.ext'+w])
    check_axioms(HERE, [PROOF], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


def check_tiles():
    # Check stride, origin, pruning and all pose/tape literals at the handover.
    commands = ['import '+PROOF, 'open TurmiteInterop.SparseReplay', 'set_option Elab.async false']
    for w in NAMES:
        _, saved = walk(w, 256, 1, 256)
        packed = snapshot((-24,-24,48,48), 4, *saved[256], True)
        commands.append(f'example : liftTile 1 1 1 {NS}.seed{w}.last = {packed} := by decide +kernel')
    run(HERE, 'lake','env','lean','--stdin', input='\n'.join(commands)+'\n')
    print('Matched all 135 dense-to-moving handovers on the actual 48 × 48 frame.')


def check_profile():
    """Independent check of the proposed counts from departure coordinates."""
    profile = lean_rows('ProfileExport.lean')
    if [r['rule'] for r in profile] != NAMES:
        raise ValueError('Profile roster changed')
    for r in profile:
        _, poses = walk(r['rule'], 512, 1, 1)
        keys = [((poses[t][0][0]+24)//16, (poses[t][0][1]+24)//16) for t in range(256,512)]
        changes = sum(a != b for a,b in zip(keys,keys[1:]))
        if (r['first_move'],r['last_move'],int(r['tile_runs']),int(r['tile_changes'])) != (
                '257','512',changes+1,changes):
            raise ValueError('Different tile run counts for '+r['rule'])
    print('Matched every tile run count against the departure coordinates.')


def export():
    rows = lean_rows('Frontier320Export.lean')
    if [r['rule'] for r in rows] != NAMES:
        raise ValueError('Export roster mismatch')
    for row, ref in zip(rows, selected()):
        if any(row[k] != v for k,v in ref.items()):
            raise ValueError('Survey differs for '+ref['rule'])
    check_receipt(rows, RECEIPT)
    schedule = lean_rows('ScheduleExport.lean')
    if [r['rule'] for r in schedule] != SHORT + PRIOR + NAMES:
        raise ValueError('Schedule roster mismatch')
    receipts = []
    for path in (HERE/'short-replay.csv', HERE/'frontier256-replay.csv', RECEIPT):
        with path.open() as f:
            receipts.extend(csv.DictReader(f))
    if [(r['rule'],r['clock']) for r in receipts] != [(r['rule'],r['clock']) for r in schedule]:
        raise ValueError('Schedule clocks differ from receipts')
    expected = dict.fromkeys(SHORT+PRIOR, '256') | dict.fromkeys(NAMES, '512')
    expected['LLRRRRLRRLRLRLRR'] = '4096'
    if {r['rule']:r['steps'] for r in schedule} != expected:
        raise ValueError('Changed prefix length')
    print('Matched all nine fields on 135 rows and the 432 proved prefix lengths.')
    print('Visit minima', Counter(r['min_visits'] for r in rows))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', action='store_true', help='rerun the two shortest numerical walks')
    group.add_argument('--all-replays', action='store_true', help='rerun all 269,760,778,950 moves')
    group.add_argument('--tapes', type=Path, help='directory with one saved RULE.tape per word')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake','build', PROOF, 'Frontier.Export')
    audit()
    check_tiles()
    check_profile()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows, args.all_replays or bool(args.tapes), RECEIPT, sample, args.tapes)
    if args.fresh:
        run(HERE, 'lake','env','leanchecker','--fresh','--verbose', PROOF)
        print('Fresh replay passed.')
