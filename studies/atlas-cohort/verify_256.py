"""Verify all additional Atlas frontier classifications through least lag 256."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re
import subprocess

from generate_256 import generated, selected
from generate_sparse import snapshot, walk
from verify_short import NAMES as SHORT, check_cases, sources as earlier_sources
from verify_frontier import HERE, CASES, FRONTIER, check_axioms, check_receipt, replay, run

RECEIPT = HERE/'frontier256-replay.csv'
NAMES = [r['rule'] for r in selected()]
NS = 'AtlasFrontier.Short.Through256'


def sources():
    earlier_sources()
    # Independent selection by subtraction, with no hypothesis on classification.
    previous = set(CASES) | set(SHORT)
    all_short = [r['rule'] for r in FRONTIER if int(r['period']) <= 256]
    if len(previous) != 146 or len(all_short) != 306 or len(set(NAMES)) != 171:
        raise ValueError('Unexpected sizes')
    if [w for w in all_short if w not in previous] != NAMES:
        raise ValueError('Unexpected frontier membership')
    if sha256((HERE/'frontier256-replay.csv').read_bytes()).hexdigest() != (
            '8e8325f9677ad1b0505ddf81a132366b2bf7fe21831bdd3d2673a5d17141dc86'):
        raise ValueError('Unexpected frontier256-replay.csv revision')
    if sha256((HERE/'frontier256-sources.csv').read_bytes()).hexdigest() != (
            '6b7be0b710976c49b5f9bc8c8fb9e138846d4f75b6ea3bfe29f69f5f1146b426'):
        raise ValueError('Unexpected frontier256-sources.csv revision')
    check_cases('frontier256-sources.csv', NAMES)
    for path, text in generated():
        if path.read_bytes() != text.encode():
            raise ValueError('Unexpected generated source '+str(path))
    for f in (HERE/'Frontier256').rglob('*.lean'):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Recovered all 171 Atlas sources and regenerated all witnesses and bounds.')


def check_tiles():
    """Compare every concrete lift against a direct sparse encoding from blank."""
    commands = ['import Frontier256.Checked', 'open TurmiteInterop.SparseReplay',
                'set_option Elab.async false']
    for namespace, words in (('AtlasFrontier.Short', SHORT), (NS, NAMES)):
        for w in words:
            # Four extra tiles on each side of [-8,8)² give [-72,72)².
            _, checkpoints = walk(w, 256, 1, 256)
            pose, tape = checkpoints[256]
            tiled = snapshot((-72,-72,144,144), 4, pose, tape, True)
            commands.append(f'example : liftTile 4 4 4 {namespace}.seed{w}.last = '
                            f'{tiled} := by decide +kernel')
    run(HERE, 'lake','env','lean','--stdin', input='\n'.join(commands)+'\n')
    print('Matched all 297 lifted checkpoints to direct tiled encodings.', flush=True)


def audit():
    snippet = (HERE.parents[1]/'docs/SparseReplay.md').read_text().split('```lean\n',1)[1].split('```',1)[0]
    run(HERE, 'lake','env','lean','--stdin', input=snippet)
    targets = ('census minima distinct totals periods primitive classified flexible cutoffs '
               'finite_check finite_classification exact_rows fits prefixes resume clocks both_batches '
               'correspondence tiled_prefix')
    names = [NS+'.'+name for name in targets.split()]
    names += ['TurmiteInterop.SparseReplay.'+t for t in ['decode_liftTile','of_tile']]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+name
                     for name in ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.seed'+w])
    check_axioms(HERE, ['Frontier256.Checked'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


def export():
    text = run(HERE,'lake','env','lean','--run','Frontier256Export.lean',stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(text)))
    if [r['rule'] for r in rows] != NAMES:
        raise ValueError('Export roster mismatch')
    for row, ref in zip(rows,selected()):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey differs for '+ref['rule'])
    check_receipt(rows,RECEIPT)
    print('Matched all nine fields on 171 rows. Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the complete proof closure')
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='rerun the two shortest numerical blank walks')
    group.add_argument('--all-replays',action='store_true',help='rerun all 333,812,611,104 physical moves')
    group.add_argument('--tapes',type=Path,help='check a directory of saved RULE.tape outputs from the walker')
    args=parser.parse_args()
    sources()
    run(HERE,'lake','build','Frontier256.Checked','Frontier.Export')
    audit()
    check_tiles()
    rows=export()
    if args.replay or args.all_replays or args.tapes:
        sample=[r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Frontier256.Checked')
        print('Fresh replay passed.')
