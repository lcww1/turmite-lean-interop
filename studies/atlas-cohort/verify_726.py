"""Verify the 55 new panels, 670 prefix proofs and local substitutions."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

from generate_726 import BOX, BITS, STOP, STEP, donors, generated, selected, proof_data, trace
from generate_continue import WORD, BOX as LARGE
from generate_reuse import BOX as NARROW
from generate_transfer import SOURCE, TARGET, generated as transfer_files
from generate_index import generated as index_files
from generate_turn import generated as turn_files
from generate_local import generated as local_files, longest
from generate_frontier import departure_counts
from generate_sparse import snapshot, walk
from progress import lean_rows
from verify_576 import NAMES as FIFTH, FOURTH, THIRD, PRIOR, SHORT, sources as earlier_sources
from verify_continue import sources as continue_sources
from verify_short import check_cases
from verify_frontier import HERE, CASES, FRONTIER, check_axioms, check_receipt, replay, run

NS = 'AtlasFrontier.Short.Through726'
RECEIPT = HERE/'frontier726-replay.csv'
PROOF = 'Frontier726.Audit'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    continue_sources()
    previous = set(CASES) | set(SHORT) | set(PRIOR) | set(THIRD) | set(FOURTH) | set(FIFTH)
    through = [r['rule'] for r in FRONTIER if int(r['period']) <= 726]
    if len(previous) != 635 or len(through) != 690 or len(set(NAMES)) != 55:
        raise ValueError('Unexpected cohort sizes')
    if [w for w in through if w not in previous] != NAMES or set(through) != previous | set(NAMES):
        raise ValueError('Selection differs from subtraction without outcome filtering')
    for path, digest in [
        (HERE/'frontier726-sources.csv', '52550bdeb8129b033e2985b35cc8eae8d9fcf5de9ae00dc6d9822aaad7c6afab'),
        (RECEIPT, '5e5d61f02a50ed1870b329a059c343441801c048bd1ae1f259f4d310687fadbc'),
    ]:
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier726-sources.csv', NAMES)
    for path,text in [*generated(),*index_files(),*transfer_files(),*turn_files(),*local_files()]:
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    files = [HERE/'Frontier726.lean', HERE/'Frontier726Export.lean', HERE/'Schedule726Export.lean', HERE/'Hits726Export.lean',
             HERE/'Detail726Export.lean', *(HERE/'LocalStudy').glob('*.lean'),
             *(HERE.parents[1]/'TurmiteInterop'/(m+'.lean') for m in ('LocalReplay','TurnReplay','SeedTransfer'))]
    for f in [*files, *(HERE/'Frontier726').rglob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Recovered 55 original Atlas cases. Regenerated every proposed witness and checkpoint.')


def audit():
    guide = (HERE.parents[1]/'docs/LocalReplay.md').read_text()
    snippet = guide.split('```lean\n',1)[1].split('```',1)[0]
    run(HERE,'lake','env','lean','--stdin',input=snippet)
    targets = {
        NS: ('census minima distinct totals periods primitive classified flexible cutoffs finite_check '
             'finite_classification exact_rows fits prefixes resume Extended.proof Trail.sound '
             'Opening.proof Opening.agree exact_seeds exact_tracks reuse_counts '
             'exact_schedule paired exact_plans horizons batch_horizons scheduled_bounds '
             'resume_plan partition disjoint unscheduled split_counts same_records line_counts '
             'both_checks combined_lines addHit ordered hit_counts rejects_loans rejects_edits'),
        NS+'.Transfer': 'donor account agree transferred split',
        'TurmiteInterop.LocalReplay': ('of_walk splice_inside splice_outside Match.start step_splice '
             'Certificate.prefix Certificate.observation Certificate.transport mask_iff run_sound '
             'sourceSegment source read_overlay decode_replace certify'),
        'TurmiteInterop.TurnReplay': ('agrees_iff Certificate.prefix trace_sound count_eq source_sound '
             'sourceSegment source read_overlay match_of_check certify'),
        'TurmiteInterop.SeedTransfer': 'total_step_le total_le exact_write read_lt_final walk_eq sound certify',
        'AtlasFrontier.LocalStudy.TurnExample': ('checked part3008 translated hit first second replay '
             'endpoint poses readings same_site_phase same_elsewhere differences wrap profile reject_errors'),
        'AtlasFrontier.LocalStudy.Control': ('first50 second50 source50 match50 hit50 poses50 first43 '
             'second43 source43 match43 hit43 poses43 source31 hit31 different replay'),
        'AtlasFrontier.Continue.'+WORD: 'transported part32768 continuation replay endpoint resume',
    }
    names = [ns+'.'+name for ns,items in targets.items() for name in items.split()]
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n for n in
                     ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.opening'+w, NS+'.Run'+w+'.track',
                      NS+'.line'+w, NS+'.Run'+w+'.recordLog'])
    check_axioms(HERE,[PROOF],names)
    print('Passed',len(names),'named axiom checks.',flush=True)


def check_tracks():
    if (BOX,BITS,STEP,STOP)!=((-40,-24,80,48),4,256,4096):
        raise ValueError('Frame or time grid changed')
    shared=donors()
    rows=lean_rows('Detail726Export.lean')
    if [r['rule'] for r in rows]!=NAMES:
        raise ValueError('Changed detail roster')
    commands=['import '+PROOF,'open TurmiteInterop TurmiteInterop.SparseReplay',
              'set_option Elab.async false','set_option maxRecDepth 65536',
              'set_option maxHeartbeats 64000000',
              f'example : {NS}.wide = (⟨-40,-24,80,48,4⟩ : Replay.Frame) := by rfl']
    def compare(expr,value):
        commands.append(f'example : {expr} = {value} := by decide +kernel')
    translations=[]
    hits=sources=entries=states=0
    for r,ref in zip(rows,selected(),strict=True):
        w=r['rule']
        _,saved=walk(w,STOP,1,16)
        src,dst,all_states=proof_data(w)
        for t in all_states:
            compare(f'{NS}.Run{w}.at{t}',snapshot(BOX,BITS,*saved[t],True))
        states+=len(all_states)
        if w in shared:
            orig,_,k,sites=shared[w]
            _,donor=walk(orig,STEP,1,STEP)
            if (donor[STEP]!=saved[STEP] or w[:k]!=orig[:k] or
                    sorted(saved[STEP][1])!=sites or sum(saved[STEP][1].values())!=STEP):
                raise ValueError('Mismatched opening '+w)
        for t,(u,(dx,dy),sites) in dst.items():
            translations.append([w,str(u),str(t),str(dx),str(dy),str(len(sites))])
            for j in (0,16):
                (x,y,d),before=saved[u+j]
                (p,q,h),after=saved[t+j]
                if (x+dx,y+dy,d)!=(p,q,h) or any(before.get(z,0)!=after.get((z[0]+dx,z[1]+dy),0)
                                                 for z in sites):
                    raise ValueError('Bad translated cell or pose')
            shifted={(x+dx,y+dy) for x,y in sites}
            if any(saved[t][1].get(z)!=saved[t+16][1].get(z)
                   for z in (saved[t][1].keys()|saved[t+16][1].keys())-shifted):
                raise ValueError('Changed background')
        cost=sum(len(s) for u,v,s in dst.values())
        if (r['seed_origin']!=(shared[w][0] if w in shared else '') or
                (int(r['translated_blocks']),int(r['footprint_entries']))!=(len(dst),cost)):
            raise ValueError('Changed reuse metadata '+w)
        sources+=len(src)
        hits+=len(dst)
        entries+=cost
        p,dx,dy=(int(ref[k]) for k in ('period','dx','dy'))
        m,line=(min(departure_counts(w,p,dx,dy,whole_line=b).values()) for b in (False,True))
        ok=any(all(w[(k+i)%len(w)]==w[i%len(w)] for i in range(line)) for k in range(1,len(w)))
        if (m!=int(ref['min_visits']) or line!=int(r['line_minimum']) or str(ok).lower()!=r['line_accepts']):
            raise ValueError('Changed grouping '+w)
    if [list(row.values()) for row in lean_rows('Hits726Export.lean')] != translations:
        raise ValueError('Source, target, displacement or footprint differs from proof log')
    if (states,sources,hits,entries,len(shared),sum(bool(s[1]) for s in shared.values()))!=(
            1690,230,271,2499,15,14):
        raise ValueError('Unexpected reuse totals')
    a,b = trace(SOURCE,1329),trace(TARGET,1329)
    if a[:1328] != b[:1328] or (a[1328][:2],b[1328][:2])!=((-4,0),(-4,-2)):
        raise ValueError('Changed first disagreement between words')
    _,saved=walk(TARGET,1327,1,1327)
    compare(NS+'.Transfer.last',snapshot(BOX,BITS,*saved[1327],True))
    steps=trace(WORD,65536)
    if (longest(steps,False)!=(31,[(13606,50362)]) or
            longest(steps,True)!=(50,[(28203,35553)])):
        raise ValueError('Control search changed')
    for t in [13606,13637,13649,28203,28253,35553,35603,50362,50393,50405]:
        _,saved=walk(WORD,t,1,t)
        compare(f'AtlasFrontier.LocalStudy.Control.at{t}',snapshot(NARROW if t<32768 else LARGE,
                                                                  BITS,*saved[t],True))
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched 1690 snapshots, 15 opening transfers, 271 translated blocks and 10 control states.')


def export():
    rows = lean_rows('Frontier726Export.lean')
    if [r['rule'] for r in rows] != NAMES:
        raise ValueError('Export roster mismatch')
    for row, ref in zip(rows, selected()):
        if any(row[k] != v for k,v in ref.items()):
            raise ValueError('Survey differs for '+ref['rule'])
    check_receipt(rows, RECEIPT)
    schedule = lean_rows('Schedule726Export.lean')
    if [r['rule'] for r in schedule] != SHORT + PRIOR + THIRD + FOURTH + FIFTH + NAMES:
        raise ValueError('Schedule roster mismatch')
    receipts = []
    for path in (HERE/'short-replay.csv', HERE/'frontier256-replay.csv',
                 HERE/'frontier320-replay.csv', HERE/'frontier420-replay.csv', HERE/'frontier576-replay.csv', RECEIPT):
        with path.open() as f:
            receipts.extend(csv.DictReader(f))
    if [(r['rule'],r['clock']) for r in receipts] != [(r['rule'],r['clock']) for r in schedule]:
        raise ValueError('Schedule clocks differ from receipts')
    expected = dict.fromkeys(SHORT+PRIOR, '256') | dict.fromkeys(THIRD, '512') | dict.fromkeys(FOURTH, '1024')
    expected.update(dict.fromkeys(FIFTH, '2048'))
    expected.update(dict.fromkeys(NAMES, '4096'))
    expected[WORD] = '65536'
    expected[TARGET] = '1327'
    if {r['rule']:r['steps'] for r in schedule} != expected:
        raise ValueError('Changed prefix length')
    print('Matched all nine fields on 55 rows and the 670 proved prefix lengths.')
    print('Visit minima', Counter(r['min_visits'] for r in rows))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', action='store_true', help='rerun the two shortest numerical walks')
    group.add_argument('--all-replays', action='store_true', help='rerun all 137,114,358,377 moves')
    group.add_argument('--tapes', type=Path, help='directory with one saved RULE.tape per word')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake','build', PROOF, 'Frontier.Export')
    audit()
    check_tracks()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows, args.all_replays or bool(args.tapes), RECEIPT, sample, args.tapes)
    if args.fresh:
        run(HERE, 'lake','env','leanchecker','--fresh','--verbose', PROOF)
        print('Fresh replay passed.')
