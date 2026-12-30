"""Verify the explicit frontier through lag 24,504, its prefixes and its offset sets."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re

from generate_24504 import selected, generated, BOX, BITS, STEP, STOP, STRIDE
import generate_24504
from generate_direct import times
from generate_frontier import departure_counts
from generate_sparse import snapshot
from verify_direct import choices
from generate_double import WORD
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_12396 import sources as earlier_sources
from verify_mega32 import sources as control_sources
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through24504'
PROOF = 'Frontier24504.Verified'
RECEIPT = HERE/'frontier24504-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    control_sources()
    batch_sources()


def batch_sources():
    """Pin membership and reproduce this batch from the original certificates."""
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=24504}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=12396}
    if (len(previous),len(through),len(NAMES))!=(882,884,2) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier24504-sources.csv','7b43f2e96608121e4ab5f51ea1263c61d908de630f6afed332fad694fc222393'),
        (RECEIPT,'034c9f599dad9b13866d9cdf158bd68a8d9e8fc97e3f13f0a199f72fe98bd6fb')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier24504-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier24504').glob('*.lean'),HERE/'Frontier24504.lean',
                 *HERE.glob('*24504Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 2 case hashes, inventory and regenerated certificates.',flush=True)


def audit():
    targets = {
        'AtlasFrontier.Frequency': 'sound',
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'checked_limits all_visits distribution '
             'line_subset alternatives Split.minima Split.cutoff all_classified '
             'scheduled_control compact_resume Split.singleton_iff Split.line_profile Split.two_lines Split.hidden Preserved.minima'),
        'AtlasFrontier.Mega32.'+WORD: (
            'replay endpoint resume first_exit0 first_exit1 first_exit2 first_exit3 '
            'same_state'),
        'AtlasFrontier.Mega32': (
            'exact_horizons minimum_size minimum_padding tight_endpoint minimum_tiled '
            'exact_support compact_origins support_count'),
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def snapshot_checks(job):
    """Replay from blank with an unbounded count per site and a direction vector.

    Send Lean a batch at a time. No need to retain the visited path or
    a copy of the Python board for every checkpoint.
    """
    index,word = job
    frame = ','.join(str(i) for i in (*BOX,BITS))
    header = [f'import Frontier24504.Moves{index:02d}',
              'open TurmiteInterop TurmiteInterop.SparseReplay',
              'set_option Elab.async false','set_option maxRecDepth 65536',
              'set_option maxHeartbeats 64000000',
              f'example : {NS}.wide = (⟨{frame}⟩ : Replay.Frame) := by rfl']
    counts = Counter()
    x = y = t = 0
    dx,dy = 0,1
    vectors = [(0,1),(1,0),(0,-1),(-1,0)]
    commands = []
    ends = times(STOP,STRIDE)
    if ends != [256, *range(STRIDE,STOP+1,STRIDE)]:
        raise ValueError('Changed checkpoint times')
    for end in ends:
        while t < end:
            turn = word[counts[x,y]%len(word)]
            counts[x,y] += 1
            dx,dy = (-dy,dx) if turn=='L' else (dy,-dx)
            x,y = x+dx,y+dy
            t += 1
        tape = {z:n%len(word) for z,n in counts.items() if n%len(word)}
        lit = snapshot(BOX,BITS,(x,y,vectors.index((dx,dy))),tape,True)
        commands.append(f'example : {NS}.Run{word}.at{t} = {lit} := by decide +kernel')
        if len(commands)==128 or t==STOP:
            run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+commands)+'\n')
            commands.clear()
    print('Matched',len(ends),'full snapshots for',word,flush=True)
    return len(ends)


def check_tracks(workers=1):
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-88,-88,160,160),4,256,524288,1024):
        raise ValueError('Changed geometry')
    if generate_24504.donors():
        raise ValueError('Unexpected opening transfer')
    details = lean_rows('Detail24504Export.lean')
    commands = ['import Frontier24504.Residue','set_option maxRecDepth 65536',
                'set_option maxHeartbeats 64000000']
    counts = Counter()
    for row,ref in zip(details,selected(),strict=True):
        w = ref['rule']
        p,dx,dy = (int(ref[k]) for k in ('period','dx','dy'))
        classes,lines = (departure_counts(w,p,dx,dy,whole_line=b) for b in (False,True))
        grouped = Counter()
        for (x,y),n in classes.items():
            grouped[dx*y-dy*x,0] += n
        if grouped!=lines:
            raise ValueError('Grouping classes by line failed for '+w)
        m,line = min(classes.values()),min(lines.values())
        if w=='LLLLRLLLRRLRLLRR':
            rare = sorted(z for z,n in classes.items() if n==1)
            if rare!=[(i,-292-i) for i in range(0,12,2)] or line!=24:
                raise ValueError('Changed minimizing classes or line minimum')
            commands.append(f'example : {NS}.Split.singletons = {rare} := by decide +kernel')
            for level,total,profile in [(-292,30,[1,4]*6),(-462,24,[4,0]*6)]:
                if (lines[dx*level,0]!=total or
                        [classes[i,level-i] for i in range(12)]!=profile):
                    raise ValueError('Changed line or residue populations')
        exact,coarse = choices(w,m),choices(w,line)
        doubled = w+w
        cutoffs = [next(j for j in range(len(w)) if doubled[a+j]!=w[j])
                   for a in range(1,len(w))]
        expected = [w,str(line),str(bool(coarse)).lower(),'', '|'.join(map(str,cutoffs))]
        if (list(row.values())!=expected or int(ref['min_visits'])!=m or
                not exact or int(ref['alternative'])!=exact[0] or not set(coarse)<=set(exact)):
            raise ValueError('Changed visit or phase data for '+w)
        for f,xs in [('exactOffsets',exact),('lineOffsets',coarse)]:
            commands.append(f'example : {NS}.{f} {NS}.line{w} = {xs} := by decide +kernel')
        counts.update(exact=len(exact),coarse=len(coarse),lost=int(exact!=coarse),failed=int(not coarse))
    if counts!=dict(exact=16,coarse=7,lost=1,failed=1):
        raise ValueError('Unexpected offset totals')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched all four offset lists and 30 thresholds.', flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = enumerate(NAMES,1)
        total = sum(pool.map(snapshot_checks,jobs))
    if total!=1026:
        raise ValueError('Unexpected checkpoint count')


def export():
    rows = lean_rows('Frontier24504Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule12396Export.lean')
    schedule = lean_rows('Schedule24504Export.lean')
    if len(earlier)!=862 or sum(r['rule']==WORD and r['steps']=='25165824' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='33554432'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=864:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 2 rows and all 864 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    parser.add_argument('--workers',type=int,default=1,choices=range(1,3),
                        help='simultaneous independent snapshot replays (default 1)')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay','--all-replays',action='store_true',help='simulate all 3,128,626,189 moves')
    group.add_argument('--tapes',type=Path,help='directory of RULE.tape outputs')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build',PROOF,'Frontier.Export')
    audit()
    check_tracks(args.workers)
    rows = export()
    if args.replay or args.tapes:
        replay(rows,True,RECEIPT,tapes=args.tapes,prefix_frame=BOX)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',PROOF)
        print('Fresh replay passed.')
