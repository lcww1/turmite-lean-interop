"""Verify the new panels, the prefix schedule and each translated computation."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from generate_1124 import selected, generated, donors, BOX, BITS, STEP, STOP
from generate_direct import NS, generated as direct
from generate_frequency import WIDTH, CUTOFF, generated as frequent
from benchmark_frequent import screen
from generate_double import WORD
from generate_sparse import walk, snapshot
from generate_frontier import departure_counts
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_quad import sources as quad_sources
from verify_876 import sources as earlier_sources, independent
from verify_short import check_cases

PROOF = 'Frontier1124.Verified'
RECEIPT = HERE/'frontier1124-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    quad_sources()
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=1124}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=876}
    if (len(previous),len(through),len(NAMES))!=(735,770,35) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier1124-sources.csv','300fb3444c7ccfe2543507d50432f58e9a60c185bb2506f0a9d6d586ba6bea4b'),
        (RECEIPT,'dfb7955d5d88b953a57883e33c247e9f95cb0dd9f8c015dd29278111a6b46462')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier1124-sources.csv',NAMES)
    for stream in (generated(),direct(),frequent()):
        for path,text in stream:
            if path.read_bytes()!=text.encode():
                raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier1124').glob('*.lean'),HERE/'Frontier1124.lean',
                 *HERE.glob('*1124Export.lean'), HERE.parents[1]/'TurmiteInterop/IntervalReplay.lean']:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 35 original case hashes, the roster and regenerated certificates.',flush=True)


def audit():
    targets = {
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'Example.line_split alternative_matches_schedule same_walk Sample.endpoint '
             'sample_counts sample_profiles long_counts both_proofs reject_higher separated'),
        NS+'.Frequency': 'Checked.segment seed_event link Certified.replay Certified.frequent source_turns',
        'AtlasFrontier.Quad.'+WORD: 'replay endpoint resume first_exit',
        'AtlasFrontier.Quad': 'exact_horizon minimum_size minimum_tiled required_padding',
        'TurmiteInterop.IntervalReplay': 'run_sound certify',
    }
    for label in [*(f'Sample{i}' for i in range(1,7)),'Long']:
        targets[NS+'.'+label] = 'certified replay all_left'
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def restrict(entries):
    counts = Counter(r[1] for r in entries)
    return [r for r in entries if counts[r[1]] >= CUTOFF]


def check_sample():
    found = screen()
    expected = []
    # Include all negatives. A second walk must recover exactly the same
    # qualifiers from the pinned inventory, before reading the proof log.
    for row in FRONTIER:
        name,period = row['rule'],int(row['period'])
        if period>1124:
            continue
        _,entries = independent(name,8192)
        kept = restrict(entries)
        profile = (period,len({e[1] for e in kept}),len(kept)) if kept else None
        if found.get(name)!=profile:
            raise ValueError('Different frequency selection for '+name)
        expected.extend(kept)
    actual = lean_rows('Hits1124Export.lean','--sample')
    if [list(r.values()) for r in actual]!=[list(map(str,r)) for r in expected]:
        raise ValueError('Benchmark sources differ from the Lean sample')
    if (len(found),len(expected),sum(h[-1] for h in expected))!=(6,299,3724):
        raise ValueError('Unexpected sample membership or phase count')
    print('Rescreened 770 rules independently and matched all 299 translations on six rules.')


def check_tracks():
    if (BOX,BITS,STEP,WIDTH,STOP,CUTOFF)!=((-56,-40,96,96),4,256,16,16384,16):
        raise ValueError('Changed geometry')
    details = lean_rows('Detail1124Export.lean')
    origins = donors()
    commands = ['import '+PROOF,'open TurmiteInterop TurmiteInterop.SparseReplay',
                'set_option Elab.async false','set_option maxRecDepth 65536',
                'set_option maxHeartbeats 64000000',
                f'example : {NS}.wide = (⟨-56,-40,96,96,4⟩ : Replay.Frame) := by rfl']
    hits = []
    n = 0
    candidates = 0
    for row,ref in zip(details,selected(),strict=True):
        w = ref['rule']
        states,all_entries = independent(w,STOP)
        entries = restrict(all_entries)
        hits.extend(entries)
        candidates += len(all_entries)
        origin = ''
        if w in origins:
            origin,_,k,sites = origins[w]
            _,other = walk(origin,STEP,1,STEP)
            if (states[STEP]!=other[STEP] or w[:k]!=origin[:k] or
                    sorted(other[STEP][1])!=sites or sum(other[STEP][1].values())!=STEP):
                raise ValueError('Borrowed opening mismatch '+w)
        for t,state in states.items():
            lit = snapshot(BOX,BITS,*state,True)
            commands.append(f'example : {NS}.Run{w}.at{t} = {lit} := by decide +kernel')
            n += 1
        p,dx,dy = (int(ref[k]) for k in ('period','dx','dy'))
        m,line = (min(departure_counts(w,p,dx,dy,whole_line=b).values()) for b in (False,True))
        ok = any(all(w[(k+i)%len(w)]==w[i%len(w)] for i in range(line)) for k in range(1,len(w)))
        expected = [w,line,str(ok).lower(),origin,len({e[1] for e in entries}),len(entries),
                    sum(e[-1]>0 for e in entries),len({e[2]//STEP for e in entries}),
                    sum(e[-2] for e in entries)]
        if list(row.values())!=list(map(str,expected)) or int(ref['min_visits'])!=m:
            raise ValueError('Rule summary changed '+w)
    actual = lean_rows('Hits1124Export.lean')
    if [list(r.values()) for r in actual]!=[list(map(str,r)) for r in hits]:
        raise ValueError('Translated blocks differ from the Lean export')
    from tracker import observations
    observations(actual,lean_rows('Trace1124Export.lean'),STOP)
    if (len(hits),len(origins),n,sum(h[-1] for h in hits),candidates)!=(68,5,2240,536,3307):
        raise ValueError('Unexpected reuse counts')
    header = commands[:6]
    for i in range(6,len(commands),256):
        run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+commands[i:i+256])+'\n')
    print('Matched 2,240 full snapshots, 5 opening transfers, 68 uses and 536 differing reads.')


def export():
    rows = lean_rows('Frontier1124Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule876Export.lean')
    schedule = lean_rows('Schedule1124Export.lean')
    if len(earlier)!=715 or sum(r['rule']==WORD and r['steps']=='131072' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    promoted = set(screen()) - set(NAMES)
    if Counter(int(r['steps']) for r in earlier if r['rule'] in promoted) != {2048:2,4096:2,8192:1}:
        raise ValueError('Unexpected benchmark horizons')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='262144'
        elif r['rule'] in promoted:
            r['steps']='8192'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=750:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 35 rows and all 750 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 58,698,745,463 moves')
    group.add_argument('--tapes',type=Path,help='directory of RULE.tape outputs')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build',PROOF,'Frontier.Export')
    audit()
    check_tracks()
    check_sample()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',PROOF)
        print('Fresh replay passed.')
