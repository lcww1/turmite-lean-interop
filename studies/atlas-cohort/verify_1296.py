"""Verify the explicit frontier through lag 1,296, its prefixes and its offset sets."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from generate_1296 import selected, generated, donors, BOX, BITS, STEP, STOP, STRIDE
from generate_direct import times
from generate_double import WORD
from generate_sparse import walk, snapshot
from generate_frontier import departure_counts
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_octa import sources as control_sources
from verify_1124 import sources as earlier_sources
from verify_876 import independent
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through1296'
PROOF = 'Frontier1296.Verified'
RECEIPT = HERE/'frontier1296-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    control_sources()
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=1296}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=1124}
    if (len(previous),len(through),len(NAMES))!=(770,801,31) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier1296-sources.csv','1440a0028b0b985c447533059730240ac92c07b77980a0fe4d5507e467f0becc'),
        (RECEIPT,'4eef9301e7c51760c455e3f196b8e262ac36dbe323cb93785ecea86ab377f8a7')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier1296-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier1296').glob('*.lean'),HERE/'Frontier1296.lean',
                 *HERE.glob('*1296Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 31 case hashes, inventory and regenerated certificates.',flush=True)


def audit():
    targets = {
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'offsets_iff unique_offsets offsets_nonempty fewer_visits rotation_threshold '
             'line_subset alternatives Example.line_split Example.cutoff all_classified '
             'scheduled_control compact_resume Spacing.opening Spacing.complete'),
        'AtlasFrontier.Octa.'+WORD: 'replay endpoint resume first_exit0 first_exit1 first_exit2 first_exit3 same_state',
        'AtlasFrontier.Octa': 'exact_horizons minimum_size minimum_padding tight_endpoint minimum_tiled',
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def choices(w,n):
    return [k for k in range(1,len(w)) if all(w[(k+i)%len(w)]==w[i%len(w)] for i in range(n))]


def check_tracks():
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-56,-56,128,112),4,256,32768,1024):
        raise ValueError('Changed geometry')
    details = lean_rows('Detail1296Export.lean')
    origins = donors()
    header = ['import '+PROOF, 'open TurmiteInterop TurmiteInterop.SparseReplay',
              'set_option Elab.async false','set_option maxRecDepth 65536',
              'set_option maxHeartbeats 64000000',
              f'example : {NS}.wide = (⟨-56,-56,128,112,4⟩ : Replay.Frame) := by rfl']
    commands = []
    n = 0
    counts = Counter()
    ends = times(STOP,STRIDE)
    if ends != [256, *range(1024,32769,1024)]:
        raise ValueError('Unexpected checkpoint positions')
    for row,ref in zip(details,selected(),strict=True):
        w = ref['rule']
        states,_ = independent(w,STOP)
        origin = ''
        if w in origins:
            origin,_,k,sites = origins[w]
            _,other = walk(origin,STEP,1,STEP)
            if (states[STEP]!=other[STEP] or w[:k]!=origin[:k] or
                    sorted(other[STEP][1])!=sites or sum(other[STEP][1].values())!=STEP):
                raise ValueError('Borrowed opening mismatch '+w)
        for t in ends:
            lit = snapshot(BOX,BITS,*states[t],True)
            commands.append(f'example : {NS}.Run{w}.at{t} = {lit} := by decide +kernel')
            n += 1
        p,dx,dy = (int(ref[k]) for k in ('period','dx','dy'))
        m,line = (min(departure_counts(w,p,dx,dy,whole_line=b).values()) for b in (False,True))
        exact,coarse = choices(w,m),choices(w,line)
        expected = [w,str(line),str(bool(coarse)).lower(),origin]
        if (list(row.values())!=expected or int(ref['min_visits'])!=m or
                not exact or int(ref['alternative'])!=exact[0] or not set(coarse)<=set(exact)):
            raise ValueError('Changed visit or phase data for '+w)
        for f,xs in [('exactOffsets',exact),('lineOffsets',coarse)]:
            commands.append(f'example : {NS}.{f} {NS}.line{w} = {xs} := by decide +kernel')
        counts.update(exact=len(exact),coarse=len(coarse),lost=int(exact!=coarse),failed=int(not coarse))
    if (n,len(origins),counts)!=(1023,13,dict(exact=218,coarse=140,lost=12,failed=5)):
        raise ValueError('Unexpected checkpoint or offset totals')
    for i in range(0,len(commands),192):
        run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+commands[i:i+192])+'\n')
    print('Matched 1,023 full snapshots, 13 opening transfers and all 62 offset lists.')


def export():
    rows = lean_rows('Frontier1296Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule1124Export.lean')
    schedule = lean_rows('Schedule1296Export.lean')
    if len(earlier)!=750 or sum(r['rule']==WORD and r['steps']=='262144' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='524288'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=781:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 31 rows and all 781 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 56,169,233,824 moves')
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
