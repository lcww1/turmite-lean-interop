"""Verify the explicit frontier through lag 6,668, its prefixes and its offset sets."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re

from generate_6668 import selected, generated, BOX, BITS, STEP, STOP, STRIDE
import generate_6668
from generate_direct import times
from generate_frontier import departure_counts
from generate_sparse import snapshot
from verify_direct import choices
from generate_double import WORD
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_mega16 import sources as control_sources
from verify_3884 import sources as earlier_sources
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through6668'
PROOF = 'Frontier6668.Verified'
RECEIPT = HERE/'frontier6668-replay.csv'
NAMES = [r['rule'] for r in selected()]


def compare_halves():
    """Count occupied tile slots, including repeated references, per checkpoint.

    A nonzero trie node stores exactly one tile. Count distinct values
    separately by rule to measure opportunities for cross-block sharing.
    """
    costs = []
    seen = {}
    common = 0
    for part in ('Half','Moves'):
        states = slots = distinct = size = 0
        for i in range(1,len(NAMES)+1):
            code = (HERE/'Frontier6668'/f'{part}{i:02d}.lean').read_text()
            size += len(code.encode())
            states += code.count('def at')
            aliases = dict(re.findall(r'def ((?:piece|later)\d+) : Nat := (0x[0-9a-f]+)',code))
            nodes = re.findall(r'\.node (\w+)',code)
            vals = {aliases.get(n,n) for n in nodes if n!='0x0'}
            slots += len(nodes)-nodes.count('0x0')
            distinct += len(vals)
            if part=='Half':
                seen[i] = vals
            else:
                common += len(vals & seen[i])
        costs.append((states,slots,distinct,size))
        print(f'{part} modules: {states:,} states, {slots:,} nonzero tiles, '
              f'{distinct:,} distinct per-rule values, {size:,} source bytes.',flush=True)
    if costs!=[(3591,150615,21822,15702243),(3584,309552,22994,21100177)] or common!=477:
        raise ValueError('Changed half-block accounting')
    print(f'{common} distinct per-rule values occur in both halves.',flush=True)


def sources():
    earlier_sources()
    control_sources()
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=6668}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=3884}
    if (len(previous),len(through),len(NAMES))!=(869,876,7) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier6668-sources.csv','42e5efdb5c49f72a353b1288a9acd44fc92fc0b2fa59de51dd7c82b0efad0f0d'),
        (RECEIPT,'19e7b5bfd18a176f586277770ce642c0e6701c37f9e57c8e9f69293eb4dac7a2')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier6668-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier6668').glob('*.lean'),HERE/'Frontier6668.lean',
                 *HERE.glob('*6668Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    compare_halves()
    print('Verified 7 case hashes, inventory and regenerated certificates.',flush=True)


def audit():
    targets = {
        'AtlasFrontier.Frequency': 'sound',
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.half Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons tradeoff scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'checked_limits all_visits distribution '
             'line_subset alternatives Example.line_split Example.cutoff all_classified '
             'scheduled_control compact_resume Hidden.minima Hidden.rare_iff Hidden.hidden'),
        'AtlasFrontier.Mega16.'+WORD: 'replay endpoint resume first_exit0 first_exit1 first_exit2 first_exit3 first_exit4 first_exit5 first_exit6 first_exit7 first_exit8 same_state',
        'AtlasFrontier.Mega16': 'exact_horizons minimum_size minimum_padding tight_endpoint minimum_tiled exact_support compact_origins support_count',
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(NS+'.Run'+w+'.'+n for n in ('early','late'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def snapshot_checks(job):
    """Replay from blank with an unbounded count per site and a direction vector.

    Send Lean a batch at a time. No need to retain a million positions or
    a copy of the Python board for every checkpoint.
    """
    index,word = job
    frame = ','.join(str(i) for i in (*BOX,BITS))
    header = [f'import Frontier6668.Moves{index:02d}',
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
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-136,-136,320,400),4,256,1048576,1024):
        raise ValueError('Changed geometry')
    if generate_6668.donors():
        raise ValueError('Unexpected opening transfer')
    details = lean_rows('Detail6668Export.lean')
    commands = ['import Frontier6668.Residue','set_option maxRecDepth 65536',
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
        if w=='LLLLLLLLLRLRRLRR':
            rare = [z for z,n in classes.items() if n==m]
            totals = sorted(lines[dx*y-dy*x,0] for x,y in rare)
            if m!=2 or totals!=[61,61,61,61,75,75,75,89]:
                raise ValueError('Changed minimizing classes or line populations')
            commands.append(f'example : {NS}.Hidden.rare = {rare} := by decide +kernel')
        if w=='LRLLRLLLLLLRLLLL':
            occupied = {i:classes[i,i-953] for i in range(20) if classes[i,i-953]}
            if occupied!={i:1 for i in [0,1,2,3,4,10,11,12,13,14]} or lines[-953*dx,0]!=10:
                raise ValueError('Changed singleton line')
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
    if counts!=dict(exact=62,coarse=28,lost=5,failed=2):
        raise ValueError('Unexpected offset totals')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched all 14 offset lists and 105 thresholds.', flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        total = sum(pool.map(snapshot_checks,enumerate(NAMES,1)))
    if total!=7175:
        raise ValueError('Unexpected checkpoint count')


def export():
    rows = lean_rows('Frontier6668Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule3884Export.lean')
    schedule = lean_rows('Schedule6668Export.lean')
    if len(earlier)!=849 or sum(r['rule']==WORD and r['steps']=='8388608' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='16777216'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=856:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 7 rows and all 856 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    parser.add_argument('--workers',type=int,default=1,choices=range(1,8),
                        help='simultaneous independent snapshot replays (default 1)')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 17,404,838,004 moves')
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
