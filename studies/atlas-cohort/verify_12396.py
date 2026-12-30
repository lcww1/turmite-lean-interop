"""Verify the explicit frontier through lag 12,396, its prefixes and its offset sets."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re

from generate_12396 import selected, generated, BOX, BITS, STEP, STOP, STRIDE
import generate_12396
from generate_direct import times
from generate_frontier import departure_counts
from generate_sparse import snapshot, walk
from verify_direct import choices
from generate_double import WORD
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_6668 import sources as earlier_sources
from verify_mega24 import sources as control_sources
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through12396'
PROOF = 'Frontier12396.Verified'
RECEIPT = HERE/'frontier12396-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    control_sources()
    batch_sources()


def batch_sources():
    """Pin membership and reproduce this batch from the original certificates."""
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=12396}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=6668}
    if (len(previous),len(through),len(NAMES))!=(876,882,6) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier12396-sources.csv','82b981de5a22294b20bbbeb14b1c6fd778c495e8460f49574250773840f89824'),
        (RECEIPT,'d491c76386e77d9e3f26a4e2c25392dba1a58dc1336262ff58a10fd7e47bf064')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier12396-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier12396').glob('*.lean'),HERE/'Frontier12396.lean',
                 *HERE.glob('*12396Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 6 case hashes, inventory and regenerated certificates.',flush=True)


def audit():
    targets = {
        'AtlasFrontier.Frequency': 'sound',
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'checked_limits all_visits distribution '
             'line_subset alternatives Example.line_split Example.cutoff all_classified '
             'scheduled_control compact_resume Hidden.minima Hidden.rare_iff Hidden.populations Hidden.hidden'),
        'AtlasFrontier.Mega24.'+WORD: (
            'replay endpoint resume first_exit0 first_exit1 first_exit2 first_exit3 '
            'first_exit4 first_exit5 same_state'),
        'AtlasFrontier.Mega24': (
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
    index,word,donor = job
    frame = ','.join(str(i) for i in (*BOX,BITS))
    header = [f'import Frontier12396.Moves{index:02d}',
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
        if t==STEP and donor:
            origin,_,k,sites = donor
            _,other = walk(origin,STEP,1,STEP)
            if (other[STEP]!=((x,y,vectors.index((dx,dy))),tape) or word[:k]!=origin[:k] or
                    sorted(tape)!=sites or sum(tape.values())!=STEP):
                raise ValueError('Borrowed opening mismatch '+word)
        lit = snapshot(BOX,BITS,(x,y,vectors.index((dx,dy))),tape,True)
        commands.append(f'example : {NS}.Run{word}.at{t} = {lit} := by decide +kernel')
        if len(commands)==128 or t==STOP:
            run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+commands)+'\n')
            commands.clear()
    print('Matched',len(ends),'full snapshots for',word,flush=True)
    return len(ends)


def check_tracks(workers=1):
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-120,-104,320,224),4,256,524288,1024):
        raise ValueError('Changed geometry')
    origins = generate_12396.donors()
    if len(origins)!=2:
        raise ValueError('Unexpected opening transfer')
    details = lean_rows('Detail12396Export.lean')
    commands = ['import Frontier12396.Residue','set_option maxRecDepth 65536',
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
        if w=='LLRLRLLLLRLRRLRR':
            rare = sorted(z for z,n in classes.items() if n==m)
            totals = [lines[dx*y-dy*x,0] for x,y in rare]
            if m!=1 or totals!=[320,318,320,318]:
                raise ValueError('Changed minimizing classes or line populations')
            commands.append(f'example : {NS}.Hidden.rare = {rare} := by decide +kernel')
        if w=='LLLLLLLRRRRRRRRR':
            if [classes[i,i+9] for i in range(24)]!=[1]*24 or lines[9*dx,0]!=24:
                raise ValueError('Changed singleton line')
        exact,coarse = choices(w,m),choices(w,line)
        doubled = w+w
        cutoffs = [next(j for j in range(len(w)) if doubled[a+j]!=w[j])
                   for a in range(1,len(w))]
        donor = origins[w][0] if w in origins else ''
        expected = [w,str(line),str(bool(coarse)).lower(),donor, '|'.join(map(str,cutoffs))]
        if (list(row.values())!=expected or int(ref['min_visits'])!=m or
                not exact or int(ref['alternative'])!=exact[0] or not set(coarse)<=set(exact)):
            raise ValueError('Changed visit or phase data for '+w)
        for f,xs in [('exactOffsets',exact),('lineOffsets',coarse)]:
            commands.append(f'example : {NS}.{f} {NS}.line{w} = {xs} := by decide +kernel')
        counts.update(exact=len(exact),coarse=len(coarse),lost=int(exact!=coarse),failed=int(not coarse))
    if counts!=dict(exact=53,coarse=25,lost=4,failed=1):
        raise ValueError('Unexpected offset totals')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched all 12 offset lists and 90 thresholds.', flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = [(i,w,origins.get(w)) for i,w in enumerate(NAMES,1)]
        total = sum(pool.map(snapshot_checks,jobs))
    if total!=3078:
        raise ValueError('Unexpected checkpoint count')


def export():
    rows = lean_rows('Frontier12396Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule6668Export.lean')
    schedule = lean_rows('Schedule12396Export.lean')
    if len(earlier)!=856 or sum(r['rule']==WORD and r['steps']=='16777216' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='25165824'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=862:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 6 rows and all 862 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    parser.add_argument('--workers',type=int,default=1,choices=range(1,7),
                        help='simultaneous independent snapshot replays (default 1)')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 10,296,553,309 moves')
    group.add_argument('--tapes',type=Path,help='directory of RULE.tape outputs')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build',PROOF,'Frontier.Export')
    audit()
    check_tracks(args.workers)
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes,prefix_frame=BOX)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',PROOF)
        print('Fresh replay passed.')
