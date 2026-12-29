"""Verify the explicit frontier through lag 2,060, its prefixes and its offset sets."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from generate_2060 import selected, generated, BOX, BITS, STEP, STOP, STRIDE
import generate_2060
import verify_direct
from generate_double import WORD
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_mega2 import sources as control_sources
from verify_1662 import sources as earlier_sources
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through2060'
PROOF = 'Frontier2060.Verified'
RECEIPT = HERE/'frontier2060-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    control_sources()
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=2060}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=1662}
    if (len(previous),len(through),len(NAMES))!=(825,844,19) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier2060-sources.csv','10751a3382293f9ff5d2c303c6da5fb491be16531790f09add833c48543bce61'),
        (RECEIPT,'1807f4d1000763e71f19375e9d47ec69e0fbbd4ecef1f71692dfb5f7bed8175b')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier2060-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier2060').glob('*.lean'),HERE/'Frontier2060.lean',
                 *HERE.glob('*2060Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 19 case hashes, inventory and regenerated certificates.',flush=True)


def audit():
    targets = {
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'checked_limits all_visits distribution '
             'line_subset alternatives Example.line_split Example.cutoff all_classified '
             'scheduled_control compact_resume Example.critical'),
        'AtlasFrontier.Mega2.'+WORD: 'replay endpoint resume first_exit0 first_exit1 first_exit2 first_exit3 same_state',
        'AtlasFrontier.Mega2': 'exact_horizons minimum_size minimum_padding tight_endpoint minimum_tiled exact_support compact_origins',
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def check_tracks():
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-72,-72,144,160),4,256,131072,1024):
        raise ValueError('Changed geometry')
    verify_direct.check_tracks(2060, generate_2060,
        (2451,2,dict(exact=148,coarse=71,lost=15,failed=3)), limits=True)


def export():
    rows = lean_rows('Frontier2060Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule1662Export.lean')
    schedule = lean_rows('Schedule2060Export.lean')
    if len(earlier)!=805 or sum(r['rule']==WORD and r['steps']=='1048576' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='2097152'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=824:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 19 rows and all 824 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 32,698,782,295 moves')
    group.add_argument('--tapes',type=Path,help='directory of RULE.tape outputs')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build',PROOF,'Frontier.Export')
    audit()
    check_tracks()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes,prefix_frame=BOX)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',PROOF)
        print('Fresh replay passed.')
