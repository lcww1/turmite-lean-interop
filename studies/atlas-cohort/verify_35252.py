"""Verify the explicit frontier through lag 35,252, its prefixes and its offset sets."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re

from generate_35252 import selected, generated, BOX, BITS, STEP, STOP, STRIDE
import generate_35252
from generate_direct import times
from generate_frontier import departure_counts
from generate_sparse import snapshot
from verify_direct import choices
from generate_double import WORD
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_24504 import sources as earlier_sources
from verify_short import check_cases

NS = 'AtlasFrontier.Short.Through35252'
PROOF = 'Frontier35252.Verified'
RECEIPT = HERE/'frontier35252-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    from verify_mega40 import sources as control_sources
    earlier_sources()
    control_sources()
    batch_sources()


def batch_sources():
    """Pin membership and reproduce this batch from the original certificates."""
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=35252}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=24504}
    if (len(previous),len(through),len(NAMES))!=(884,886,2) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    if len(FRONTIER)!=886 or through!=set((HERE/'frontier-words.txt').read_text().splitlines()):
        raise ValueError('The proved roster does not cover the pinned frontier')
    for path,digest in [
        (HERE/'frontier35252-sources.csv','c2271360d044591fb0fdec803d4f8145d98823525ed9f1333e7d65219680cd8c'),
        (RECEIPT,'0e53bbb8ce0c3210c75c39fd5f9411fd194734ee09808bf9978e8d4bda28143f')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    by_outcome = {k:[r for r in FRONTIER if r['outcome']==k] for k in ('flexible','rigid')}
    for k,n,total,expected in [('flexible',867,668168,[618,186,49,10,2,1,0,1]),
                               ('rigid',19,5244,[0,8,8,3,0,0,0,0])]:
        group = by_outcome[k]
        counts = Counter(int(r['min_visits']) for r in group)
        if (len(group)!=n or sum(int(r['period']) for r in group)!=total or
                [counts[i] for i in range(1,9)]!=expected):
            raise ValueError('Final visit census differs for '+k)
    counts = Counter(len(choices(r['rule'],int(r['min_visits']))) for r in FRONTIER)
    if (sum(k*n for k,n in counts.items())!=5596 or
            [counts[i] for i in range(14)]!=[19,28,45,53,77,74,117,155,129,104,62,12,9,2]):
        raise ValueError('Final offset census differs')
    check_rotations()
    check_cases('frontier35252-sources.csv',NAMES)
    for path,text in generated():
        if path.read_bytes()!=text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier35252').glob('*.lean'),HERE/'Frontier35252.lean',
                 *HERE.glob('*35252Export.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 2 case hashes, inventory and regenerated certificates.',flush=True)


def check_rotations():
    """Check literal spellings and shifts, independent of Lean's bit set."""
    by_word = {r['rule']:r for r in FRONTIER}
    directed = Counter()
    mixed = set()
    most = set()
    for w,r in by_word.items():
        if len(choices(w,int(r['min_visits'])))==13:
            most.add(w)
        for i in range(1,len(w)):
            v = w[i:]+w[:i]
            if v not in by_word:
                continue
            s = by_word[v]
            if r['period']==s['period']:
                raise ValueError('Unchanged lag under rotation '+w)
            outcome = (r['outcome'],s['outcome'])
            directed[outcome] += 1
            if outcome==('rigid','flexible'):
                mixed.add((w,i,v))
    if directed!={('flexible','flexible'):200,('rigid','flexible'):2,('flexible','rigid'):2}:
        raise ValueError('Changed rotation counts')
    if mixed!={('LLLRLLRLRLRR',4,'LLRLRLRRLLLR'),('LLLRLRRLLRRLRRLR',1,'LLRLRRLLRRLRRLRL')}:
        raise ValueError('Changed mixed rotations')
    u,v = 'LLLLLLLRLLLLLLRL','LLLLLRLLLLLLRLLL'
    if most!={u,v} or u[2:]+u[:2]!=v:
        raise ValueError('Changed maximum offset examples')
    print('Matched all 204 directed shifts, including the two mixed pairs.',flush=True)


def audit():
    targets = {
        'AtlasFrontier.Histogram': (
            'exact_count Table.fits_of Table.frequency_at Table.check '
            'Table.count_eq Table.in_range test_iff profile_eq pack_append tally_join split join complete'),
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds opening_counts Extended.head Extended.proof '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds resume_plan '
             'partition disjoint unscheduled split_counts same_records line_counts combined_lines '
             'checked_limits all_visits distribution visit_census offset_census '
             'line_subset alternatives Split.minima Split.cutoff all_classified '
             'scheduled_control compact_resume Preserved.minima Preserved.cutoff '
             'Split.assembled Preserved.assembled Split.by_line Split.by_class Split.support Split.periods Split.counts Split.least_line '
             'Preserved.by_line Preserved.by_class Preserved.support Preserved.periods '
             'Preserved.counts Preserved.least_line '
             'Cyclic.mixed_iff Cyclic.witnesses Cyclic.most_offsets '
             'Cyclic.related_iff Cyclic.shift_counts Cyclic.period_changes'),
        'AtlasFrontier.Mega40.'+WORD: (
            'replay endpoint resume first_exit0 first_exit1 first_exit2 first_exit3 '
            'same_state'),
        'AtlasFrontier.Mega40': (
            'exact_horizons minimum_size minimum_padding tight_endpoint minimum_tiled '
            'exact_support compact_origins support_count'),
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track', NS+'.line'+w])
    check_axioms(HERE,[PROOF],names,'''open AtlasFrontier.Histogram
-- No carry, out-of-range slot, alias or incorrect counter is accepted.
def table : Table := ⟨2,2,fun z => z.1.toNat,fun i => (i,0),6⟩
example : table.valid [(0,0),(1,0),(0,0)] = true := by decide +kernel
example : ({table with code := 4}).valid [(0,0),(0,0),(0,0),(0,0)] = false := by decide +kernel
example : ({table with slots := 1}).valid [(0,0),(1,0),(0,0)] = false := by decide +kernel
example : table.valid [(0,0),(1,0),(0,1)] = false := by decide +kernel
example : table.valid [(0,0),(1,0),(1,0)] = false := by decide +kernel
example : table.minimum 2 = false := by decide +kernel
''')
    print('Passed',len(names),'named axiom checks.',flush=True)


def snapshot_checks(job):
    """Replay from blank with an unbounded count per site and a direction vector.

    Send Lean a batch at a time. No need to retain the visited path or
    a copy of the Python board for every checkpoint.
    """
    index,word = job
    frame = ','.join(str(i) for i in (*BOX,BITS))
    header = [f'import Frontier35252.Moves{index:02d}',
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
    if (BOX,BITS,STEP,STOP,STRIDE)!=((-136,-72,224,160),4,256,524288,1024):
        raise ValueError('Changed geometry')
    if generate_35252.donors():
        raise ValueError('Unexpected opening transfer')
    details = lean_rows('Detail35252Export.lean')
    commands = ['import Frontier35252.Residue','set_option maxRecDepth 65536',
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
        levels=sorted({key//dx for key,_ in lines})
        rings=[[classes[x,s+(dy//dx)*x] for x in range(dx)] for s in levels]
        shifts=[next(i for i in range(1,dx+1) if ring[i:]+ring[:i]==ring) for ring in rings]
        totals=(len(classes),sum(r.count(1) for r in rings),sum(1 in r for r in rings))
        if p==33136:
            if (levels!=list(range(-130,-65)) or shifts!=[6]*12+[66]+[22]*52 or
                    totals!=(3681,204,27) or line!=18 or
                    rings[-1]!=([0]*15+[1,1,1,1,0,1,1])*3):
                raise ValueError('Changed minimum or spatial period at 33,136')
        elif (p!=35252 or levels!=list(range(-1562,-1447)) or shifts!=[1]*6+[26]*109 or
              totals!=(2620,17,13) or line!=1 or rings[112]!=[0]*25+[1]):
            raise ValueError('Changed minimum or spatial period at 35,252')
        if any(sum(v)!=lines[dx*s,0] for s,v in zip(levels,rings,strict=True)):
            raise ValueError('Incorrect line sums')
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
    if counts!=dict(exact=21,coarse=11,lost=1,failed=1):
        raise ValueError('Unexpected offset totals')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched both spatial profiles, all four offset lists and 30 thresholds.', flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = enumerate(NAMES,1)
        total = sum(pool.map(snapshot_checks,jobs))
    if total!=1026:
        raise ValueError('Unexpected checkpoint count')


def export():
    rows = lean_rows('Frontier35252Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule24504Export.lean')
    schedule = lean_rows('Schedule35252Export.lean')
    if len(earlier)!=864 or sum(r['rule']==WORD and r['steps']=='33554432' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='41943040'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=866:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 2 rows and all 866 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    parser.add_argument('--workers',type=int,default=1,choices=range(1,3),
                        help='simultaneous independent snapshot replays (default 1)')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay','--all-replays',action='store_true',help='simulate all 2,503,353,290 moves')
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
