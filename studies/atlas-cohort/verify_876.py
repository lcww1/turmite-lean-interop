"""Verify the new panels, the prefix schedule and each translated computation."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

from generate_876 import selected, generated, donors, BOX, BITS, STEP, STOP
from generate_interval import WIDTH, generated as intervals, NS
from generate_double import WORD
from generate_bindings import generated as bindings
from generate_sparse import walk, snapshot
from generate_frontier import departure_counts
from progress import lean_rows
from verify_frontier import HERE, FRONTIER, check_axioms, check_receipt, replay, run
from verify_double import sources as double_sources
from verify_726 import sources as earlier_sources
from verify_short import check_cases

PROOF = 'Frontier876.Verified'
RECEIPT = HERE/'frontier876-replay.csv'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    double_sources()
    through = {r['rule'] for r in FRONTIER if int(r['period'])<=876}
    previous = {r['rule'] for r in FRONTIER if int(r['period'])<=726}
    if (len(previous),len(through),len(NAMES))!=(690,735,45) or through-previous!=set(NAMES):
        raise ValueError('Selection differs from the pinned inventory')
    for path,digest in [
        (HERE/'frontier876-sources.csv','ffabb2e76439498832f310d86754fc9497a5a375426a331dafa6236af4e7efd2'),
        (RECEIPT,'faf2c2e1efb2d4bedd80d41f2c2bec51d017566318a7d10d5ce30674b6d449bc')]:
        if sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier876-sources.csv',NAMES)
    for stream in (generated(),intervals(),bindings()):
        for path,text in stream:
            if path.read_bytes()!=text.encode():
                raise ValueError('Changed generated source '+str(path))
    for path in [*(HERE/'Frontier876').glob('*.lean'),HERE/'Frontier876.lean',
                 *HERE.glob('*876Export.lean'), HERE.parents[1]/'TurmiteInterop/IntervalReplay.lean']:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))
    print('Verified 45 original case hashes, the roster and regenerated certificates.',flush=True)


def audit():
    guide = (HERE.parents[1]/'docs/IntervalReplay.md').read_text()
    snippet = guide.split('```lean\n',1)[1].split('```',1)[0]
    run(HERE,'lake','env','lean','--stdin',input=snippet)
    targets = {
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows exact_seeds exact_tracks reuse_counts Trail.sound '
             'Extended.proof exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds '
             'resume_plan partition disjoint unscheduled split_counts same_records line_counts '
             'both_checks combined_lines event_of_check event_of_cut Event.seed_match '
             'Event.turnSeed_match Event.exactHit_match Event.turnHit_match observed_exact observed_read '
             'observed_turn observed_instruction seed_event link aligned read_counts locations '
             'all_different Translation.separated Example.two_copies Example.line_split '
             'Example.frequent_sources Mixed.translated Mixed.shape Example.reject_counts Example.reject_edits bind_one bind_cons '
             'Checked.trail Indexed.sources indexed_logs distinct_sources'),
        NS+'.Reads': ('checked certify read_iff tally consume_sound sound seed_unequal '
                      'difference_at paired'),
        'TurmiteInterop.IntervalReplay': 'exactStep_iff turnHit_iff apply_sound run_sound certify',
        'AtlasFrontier.Double.'+WORD: 'replay endpoint resume',
        'AtlasFrontier.Double': 'extremes required_bounds required_padding',
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track',
                      NS+'.line'+w, NS+'.Run'+w+'.recordLog',NS+'.Run'+w+'.indexed'])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def independent(w,stop=STOP):
    """Replay with a direction vector and unreduced visit counts, without matches()."""
    x = y = 0
    dx,dy = 0,1
    vectors = [(0,1),(1,0),(0,-1),(-1,0)]
    path,states = [],{}
    counts = Counter()
    for t in range(stop+1):
        pose = (x,y,vectors.index((dx,dy)))
        if t and t%STEP==0:
            states[t] = pose,{z:n%len(w) for z,n in counts.items() if n%len(w)}
        if t==stop:
            break
        phase = counts[x,y]%len(w)
        counts[x,y] += 1
        path.append((*pose,phase))
        dx,dy = (-dy,dx) if w[phase]=='L' else (dy,-dx)
        x,y = x+dx,y+dy
    first = {}
    entries = []
    for t in range(STEP,stop,WIDTH):
        block = path[t:t+WIDTH]
        key = block[0][2],tuple(w[c] for _,_,_,c in block)
        if key not in first:
            first[key] = t
            continue
        u = first[key]
        dx,dy = path[t][0]-path[u][0],path[t][1]-path[u][1]
        if not (dx or dy):
            continue
        d = 0
        for a,b in zip(path[u:u+WIDTH],block,strict=True):
            if (a[0]+dx,a[1]+dy,a[2])!=b[:3] or w[a[3]]!=w[b[3]]:
                raise ValueError('Pose or letter mismatch '+w)
            d += a[3]!=b[3]
        entries.append([w,u,t,dx,dy,len({p[:2] for p in block}),d])
    return states,entries


def check_tracks():
    if (BOX,BITS,STEP,WIDTH,STOP)!=((-40,-40,80,80),4,256,16,8192):
        raise ValueError('Changed geometry')
    details = lean_rows('Detail876Export.lean')
    origins = donors()
    commands = ['import '+PROOF,'open TurmiteInterop TurmiteInterop.SparseReplay',
                'set_option Elab.async false','set_option maxRecDepth 65536',
                'set_option maxHeartbeats 64000000',
                f'example : {NS}.wide = (⟨-40,-40,80,80,4⟩ : Replay.Frame) := by rfl']
    hits = []
    n = 0
    for row,ref in zip(details,selected(),strict=True):
        w = ref['rule']
        states,entries = independent(w)
        hits.extend(entries)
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
    actual = lean_rows('Hits876Export.lean')
    if [list(r.values()) for r in actual]!=[list(map(str,r)) for r in hits]:
        raise ValueError('Translated blocks differ from the Lean export')
    from tracker import observations
    paths = observations(actual,lean_rows('Trace876Export.lean'))
    sample = paths['LLLLLLLLLLLLRLRR']
    comparison = []
    for t,seq in [(336,sample[448][0]),(448,sample[448][1]),(496,sample[496][1])]:
        for i,(x,y,h,phase) in enumerate(seq):
            turn = 'LLLLLLLLLLLLRLRR'[phase] if i<16 else ''
            comparison.append(list(map(str,[t,i,x,y,'NESW'[h],phase if i<16 else '',turn])))
    if [list(r.values()) for r in lean_rows('Example876Export.lean')]!=comparison:
        raise ValueError('Illustrated square disagrees with the mathematical walk')
    if (len(hits),len(origins),n,sum(h[-1] for h in hits))!=(1568,9,1440,6831):
        raise ValueError('Unexpected coverage')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched 1,440 complete snapshots, 9 transfers, 1,568 pairs and 6,831 differing reads.')


def export():
    rows = lean_rows('Frontier876Export.lean')
    for row,ref in zip(rows,selected(),strict=True):
        if any(row[k]!=v for k,v in ref.items()):
            raise ValueError('Survey disagreement '+ref['rule'])
    check_receipt(rows,RECEIPT)
    earlier = lean_rows('Schedule726Export.lean')
    schedule = lean_rows('Schedule876Export.lean')
    if len(earlier)!=670 or sum(r['rule']==WORD and r['steps']=='65536' for r in earlier)!=1:
        raise ValueError('Changed initial schedule')
    for r in earlier:
        if r['rule']==WORD:
            r['steps']='131072'
    expected = earlier+[dict(rule=r['rule'],clock=r['clock'],steps=str(STOP)) for r in rows]
    if schedule!=expected or len({r['rule'] for r in schedule})!=715:
        raise ValueError('Changed schedule or clock')
    print('Matched all nine fields on 45 rows and all 715 prefix lengths.')
    print('Visit minima',Counter(r['min_visits'] for r in rows))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of the cumulative proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay',action='store_true',help='simulate the two shortest new entrances')
    group.add_argument('--all-replays',action='store_true',help='simulate all 67,661,655,722 moves')
    group.add_argument('--tapes',type=Path,help='directory of RULE.tape outputs')
    args = parser.parse_args()
    sources()
    run(HERE,'lake','build',PROOF,'Frontier876.Tests','Frontier.Export')
    audit()
    check_tracks()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows,args.all_replays or bool(args.tapes),RECEIPT,sample,args.tapes)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',PROOF)
        print('Fresh replay passed.')
