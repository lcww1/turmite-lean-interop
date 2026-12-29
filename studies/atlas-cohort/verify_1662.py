"""Verify the explicit frontier through lag 1,662, its prefixes and its offset sets."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from generate_1662 import selected, generated, BOX, BITS, STEP, STOP, STRIDE
import generate_1662
import verify_direct
from generate_double import WORD
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_mega import sources as control_sources
from verify_1296 import sources as earlier_sources
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through1662'
PROOF = 'Frontier1662.Verified'
RECEIPT = HERE/'frontier1662-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    control_sources()
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=1662}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=1296}
    if (len(previous),len(through),len(NAMES))!=(801,825,24) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier1662-sources.csv','63458ebdde88441ea5a5a58f71be781083e52bbe2b476f215b1757aa00abe0cc'),
        (RECEIPT,'7a35e5ec2e4f4d6575d183f7825e649277f699589c17dece96e99225a7a62420')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier1662-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier1662').glob('*.lean'),HERE/'Frontier1662.lean',
                 *HERE.glob('*1662Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 24 case hashes, inventory and regenerated certificates.',flush=True)


def audit():
    targets = {
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'sharp_iff agrees_iff checked_limits all_visits distribution '
             'line_subset alternatives Example.line_split Example.cutoff all_classified '
             'scheduled_control compact_resume Example.longest'),
        'AtlasFrontier.Mega.'+WORD: 'replay endpoint resume first_exit0 first_exit1 first_exit2 same_state',
        'AtlasFrontier.Mega': 'exact_horizons minimum_size minimum_padding tight_endpoint minimum_tiled exact_support',
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def check_tracks():
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-56,-72,112,128),4,256,65536,1024):
        raise ValueError('Changed geometry')
    verify_direct.check_tracks(1662, generate_1662,
        (1560,3,dict(exact=178,coarse=110,lost=13,failed=3)), limits=True)


def export():
    rows = lean_rows('Frontier1662Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule1296Export.lean')
    schedule = lean_rows('Schedule1662Export.lean')
    if len(earlier)!=781 or sum(r['rule']==WORD and r['steps']=='524288' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='1048576'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=805:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 24 rows and all 805 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 51,687,342,196 moves')
    group.add_argument('--tapes',type=Path,help='directory of RULE.tape outputs')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build',PROOF,'Frontier.Export')
    audit()
    check_tracks()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',PROOF)
        print('Fresh replay passed.')
