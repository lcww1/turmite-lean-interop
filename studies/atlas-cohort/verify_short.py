"""Verify 126 conditional Atlas classifications and two complete blank walks."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re
import subprocess

from generate_short import generated, selected, checkpoints
from generate_segments import EXAMPLES, generated as segments
from verify_frontier import (HERE, ROOT, CASES, FRONTIER, SURVEY, check_axioms, check_receipt,
                             replay, run, sources as common_sources)

RECEIPT = HERE/'short-replay.csv'
NAMES = [row['rule'] for row in selected()]


def check_cases(manifest, names):
    """Reverse import and diagnostics edits before checking each original digest."""
    with (HERE/manifest).open() as stream:
        pins = list(csv.DictReader(stream))
    if [r['case'] for r in pins] != names:
        raise ValueError('Unexpected source manifest')
    for pin in pins:
        w = pin['case']
        text = (HERE/f'Frontier/Atlas/{w}.lean').read_text()
        text = text.replace('import Frontier.Atlas.Propagation\n','import Propagation\n',1)
        prefix = f'#print axioms TurmiteLean.Highways.Frontier.{w}.'
        text += prefix+'prepared\n'+prefix+'blank_if_entry\n'
        if sha256(text.encode()).hexdigest() != pin['sha256']:
            raise ValueError('Unexpected upstream edit for '+w)


def sources():
    common_sources()
    # Independently select the remaining short records from the pinned inventory.
    expected = [r['rule'] for r in FRONTIER if r['rule'] not in CASES and int(r['period'])<=196]
    if len(set(NAMES)) != 126 or expected != NAMES:
        raise ValueError('Unexpected membership')
    check_cases('short-sources.csv', NAMES)
    for path,text in [*generated(), *checkpoints(), *segments()]:
        if path.read_text() != text:
            raise ValueError('Changed generated source '+path.name)
    for f in [*(HERE/'ShortFrontier').glob('*.lean'), *HERE.glob('Short*.lean'),
              *HERE.glob('Segmented*.lean'), *(HERE/'Segmented').glob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Verified 126 original case digests and regenerated proof inputs.')


def audit():
    snippet = (ROOT/'docs/SegmentedReplay.md').read_text().split('```lean\n',1)[1].split('```',1)[0]
    run(HERE,'lake','env','lean','--stdin',input=snippet)
    targets = {
        'TurmiteInterop.Replay.Frame':
            'separate digit_put read_put advance_sound run_sound certify chain_sound '
            'Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier': 'Window.replay_report Window.replay_entry Evidence.of_replay resume_entry',
        'AtlasFrontier.Short':
            'census minima distinct totals primitive classified flexible cutoffs finite_check '
            'finite_classification Seed.proof exact_rows fits prefixes resume clocks',
        'AtlasFrontier.Verified.LR': 'reject_overflow',
        'AtlasFrontier.Verified.LLLLLLRRLRL': 'reject_modified_checkpoint complete_chain',
    }
    for w in NAMES:
        targets['TurmiteLean.Highways.Frontier.'+w] = 'continuation prepared blank_if_entry'
        targets['AtlasFrontier.'+w] = 'evidence'
    for w,n,p,dx,dy,step in EXAMPLES:
        ns='AtlasFrontier.Verified.'+w
        targets[ns] += ' primitive evidence replay cutoff match_panel entry classified result'
        targets[ns] += ''.join(' part'+str(t) for t in [*range(step,n,step),n])
    names = [ns+'.'+item for ns,t in targets.items() for item in t.split()]
    names += ['AtlasFrontier.Short.seed'+w for w in NAMES]
    check_axioms(HERE,['ShortFrontier.Checked'],names)
    print(f'Passed {len(names)} axiom checks.',flush=True)


def export():
    complete = run(HERE,'lake','env','lean','--run','ShortExport.lean','--complete',
                   stdout=subprocess.PIPE).stdout
    verified = list(csv.DictReader(StringIO(complete)))
    with SURVEY.open() as stream:
        survey = {r['rule']:r for r in csv.DictReader(stream)}
    if {r['rule']:int(r['clock']) for r in verified} != {w:t for w,t,*_ in EXAMPLES}:
        raise ValueError('Completed replay clocks differ')
    for r in verified:
        if any(r[k]!=v for k,v in survey[r['rule']].items()):
            raise ValueError('Completed result differs from survey')
    print('Matched both unconditional classifications to the survey.')
    text = run(HERE,'lake','env','lean','--run','ShortExport.lean',stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(text)))
    if [r['rule'] for r in rows] != NAMES:
        raise ValueError('Export roster mismatch')
    for row, ref in zip(rows,selected()):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey differs for '+ref['rule'])
    check_receipt(rows,RECEIPT)
    print('Matched all nine fields on 126 rows. Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the complete proof closure')
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='rerun the two shortest numerical blank walks')
    group.add_argument('--all-replays',action='store_true',help='rerun all 195,572,938,436 physical moves')
    group.add_argument('--tapes',type=Path,help='check a directory of saved RULE.tape outputs from the walker')
    args=parser.parse_args()
    sources()
    run(HERE,'lake','build','ShortFrontier.Checked','Frontier.Export')
    audit()
    rows=export()
    if args.replay or args.all_replays or args.tapes:
        sample=[r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','ShortFrontier.Checked')
        print('Fresh replay passed.')
