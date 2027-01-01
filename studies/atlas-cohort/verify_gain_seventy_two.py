"""Audit the 75,497,472-move LLRRLLR prefix and its northwest record log."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_seventy_two as gen
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

CLOCKS = [gen.START,gen.EXIT,71_220_625,71_220_626,71_252_643,71_331_190,
          71_331_222,71_479_979,gen.STOP]
EAST = 78_026_023
PROPOSAL = 80_668_928
APPROACH = 80_669_013
ENTRANCE = 80_669_075


def width(prefix):
    """Count the maximal elements at a single horizon."""
    return sum(all(a > x or b < y or (a,b) == (x,y) for _,a,b in prefix)
               for _,x,y in prefix)


def history(forecast):
    """Independent single-cell simulator. Track the best height per cutoff."""
    board, best, entries, sample = {}, {}, [], []
    x = y = face = west = 0
    stripe = {(-168,y) for y in range(94,100)}
    fixed = {(a,b) for a in range(-175,-168) for b in range(90,95)
             if b <= 92 or b == 93 and a >= -174 or b == 94 and -173 <= a <= -170}
    future = {z:0 for z in fixed|stripe}
    for t in range(ENTRANCE+1 if forecast else gen.STOP+1):
        if t == gen.STOP:
            if (west,len(entries),(x,y,face)) != (42996,192,(2,-18,2)):
                raise ValueError('Unexpected western history at 75,497,472')
            final = {z:u for z,u in board.items() if u}
            records = entries.copy()
            sizes = [width(records[:i+1]) for i in range(len(records))]
            high = [t for (t,_,_),k in zip(records,sizes,strict=True) if k == max(sizes)]
            if (max(sizes),sizes[-1],high) != (18,14,[71252643,71252675]):
                raise ValueError('Unexpected single-prefix sizes')
            counts = {}
            for time,a,b in sample:
                if (a,b) not in fixed:
                    raise ValueError(f'Off-sample departure at {time}')
                counts[a,b] = counts.get((a,b),0)+1
            invisible = {z:c for z,c in counts.items() if z not in final}
            if (sample[1],len(sample),len(counts),invisible) != (
                    (71220625,-169,90),37,12,{(-169,90):7,(-170,90):7}):
                raise ValueError('Unexpected sample history')
            if not forecast:
                break
        if t < gen.EXIT and not gen.inside(gen.SMALL,(x,y)):
            raise ValueError('Unexpected early exit')
        if t == gen.EXIT and (x,y,face) != (-185,38,3):
            raise ValueError('Unexpected first west exit')
        if t < EAST and not gen.inside(gen.BOX,(x,y)):
            raise ValueError('Unexpected early exit from expanded frame')
        if t == EAST and (x,y,face) != (200,85,1):
            raise ValueError('Unexpected first east exit')
        if t in (PROPOSAL,ENTRANCE):
            key = 'late' if t == PROPOSAL else 'atClock'
            tape = {z:u for z,u in board.items() if u}
            box = (-200,-208,416,400)
            if not all(gen.inside(box,z) for z in tape):
                raise ValueError(f'Forecast outside the frame at {t}')
            value = snapshot(box,4,(x,y,face),tape,True)
            if f'def {key} : Snapshot := {value}' not in (HERE/'GainOnly/Tape.lean').read_text().splitlines():
                raise ValueError(f'Forecast differs from {key} at {t}')
            if t == ENTRANCE:
                break
        if t == APPROACH:
            target = 0x1224072c441646471ac438d821
            for a,b in fixed:
                expected = (target >> (3*(a+175+7*(b-90)))) & 7
                if board.get((a,b),0) != expected or not future[a,b]:
                    raise ValueError(f'Unexpected fixed phase at {(a,b)}')
            if (x,y,face) != (-169,100,3) or sum(future[z] for z in fixed) != 176:
                raise ValueError('Unexpected approach or sample counts')
            if any((board.get(z,0),future[z]) != (3,3) for z in stripe):
                raise ValueError('Unexpected stripe phase or count')
        if t < APPROACH:
            if x <= gen.CUT and y >= 90 and (x,y) not in fixed:
                raise ValueError(f'Broken guard at {t}')
            if t >= gen.STOP and (x,y) in future:
                future[x,y] += 1
        if t < gen.STOP:
            if (x,y) in stripe:
                raise ValueError(f'Stripe departure at {t}')
            if x <= gen.CUT:
                west += 1
                if y >= 90:
                    sample.append((t,x,y))
                if x not in best or best[x] < y:
                    entries.append((t,x,y))
                    for a in range(x,gen.CUT+1):
                        best[a] = max(y,best.get(a,y))
        u = board.get((x,y),0)
        face = (face + (3 if gen.GAIN[u] == 'L' else 1)) & 3
        board[x,y] = (u+1) % len(gen.GAIN)
        x += (0,1,0,-1)[face]
        y += (1,0,-1,0)[face]
    if forecast:
        print('Numerical prediction only. East exit at 78,026,023. '
              'The proposed late and entrance tapes agree. '
              'The 37-probe approach test passes after 176 + 18 further probe departures.')
    return final,records,sample,future


def regenerate():
    actual = set(gen.OUT.glob('Block*.lean'))
    count = 0
    for path,source in gen.files():
        if source.encode() != path.read_bytes():
            raise ValueError('Regeneration differs at '+str(path))
        actual.discard(path)
        count += 1
    if count != 619 or actual:
        raise ValueError(f'Unexpected generated files: {count}, extras {actual}')
    print('Regeneration matched all', count, 'generated files.')


def documented(records):
    """Check the printed table, including the width right after each departure."""
    rows = []
    for i,(time,x,y) in enumerate(records,1):
        prefix = records[:i]
        rows.append(f'| {time:,} | −{-x} | {y} | {width(prefix)} |')
    note = (HERE/'GAIN-SEVENTY-TWO.md').read_text()
    table = note.split('| Time | x | y | Sites |')[1].split('</details>')[0]
    if table.strip().splitlines()[1:] != rows:
        raise ValueError('Printed record table does not match the scan')


def numerical(golly=None,forecast=False):
    board,records,sample,future = history(forecast)
    documented(records)
    record_list = ','.join(f'({t},({a},{b}))' for t,a,b in records)
    touch_list = ','.join(f'({t},({a},{b}))' for t,a,b in sample)
    lines = ['import GainSeventyTwo.Profile','import GainSeventyTwo.Surcharge',gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainSeventyTwo.LLRRLLR',
             'open AtlasFrontier.LastFailure.LLRRLLR (band)',
             f'example : ledger = [{record_list}] := by decide +kernel',
             f'example : touches = [{touch_list}] := by decide +kernel']
    if forecast:
        for (x,y),count in sorted(future.items()):
            if x <= gen.CUT:
                lines.append(f'example : GainSeventyTwo.prediction ({x},{y}) = {count} := by decide +kernel')
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE,'c++','-std=c++17','-O3','replay_frontier.cpp','-o',exe)
        for t in CLOCKS:
            raw = subprocess.check_output([exe],input=f'{gen.GAIN} {t}\n'.encode())
            head,_,cells = raw.partition(b'\n')
            x,y,h,w,e,s,n = map(int,head.split())
            stride = e-w+1
            if len(cells) != stride*(n-s+1):
                raise ValueError(f'Truncated tape at {t}')
            box = gen.SMALL if t <= gen.EXIT else gen.BOX
            if not (gen.inside(box,(w,s)) and gen.inside(box,(e,n))):
                raise ValueError(f'Previous write outside frame at {t}')
            tape = {(w+i%stride,s+i//stride):v for i,v in enumerate(cells) if v}
            if golly:
                state = json.loads((golly/f'run-{t}'/'state.json').read_text())
                expected = dict(format='turmite-golly-state-v1',rule=gen.GAIN,step=t,
                                head=[x,y,h,1],cells=[[u,v,c] for (u,v),c in tape.items()])
                def canonical(obj):
                    return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
                if canonical(state) != canonical(expected):
                    raise ValueError(f'Golly mismatch at {t}')
                print('Golly endpoint',t,sha256(canonical(state)).hexdigest())
            value = '('+snapshot(box,3,(x,y,h),tape,True)+' : Snapshot)'
            lines.append(f'example : at{t} = {value} := by decide +kernel')
            if t == gen.EXIT:
                expanded = '('+snapshot(gen.BOX,3,(x,y,h),tape,True)+' : Snapshot)'
                lines.append(f'example : after{t} = {expanded} := by decide +kernel')
            if t == gen.STOP:
                if (x,y,h,w,e,s,n,len(tape)) != (2,-18,2,-189,199,-196,186,102015) or board != tape:
                    raise ValueError('Unexpected final bounds, head or tape')
                print('Nonzero cells at endpoint',len(tape))
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(lines)+'\n')
    print('All 192 records, 37 departures and nine full endpoint tapes agree.')
    return gen.stages(records,sample)[1:]


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainSeventyTwo.LLRRLLR AtlasFrontier.GainForty.Records
example : test (-169) 17 (points ledger 71252644) = false := by decide +kernel
example : verifyFirst 71479979 (-169) ledger = false := by decide +kernel
example : verifyFirst 71479980 (-169) ledger = true := by decide +kernel
example : permitted 71252642 (-188,33) = false := by decide +kernel
example : permitted 71252643 (-188,33) = true := by decide +kernel
example : permitted 71220624 (-169,90) = false := by decide +kernel
example : permitted 71220625 (-169,90) = true := by decide +kernel
example : permitted 71220625 (-170,90) = false := by decide +kernel
example : isolated 71220625 1 (-169,90) = true := by decide +kernel
example : isolated 71220625 1 (-170,90) = false := by decide +kernel
example : isolated 71220625 2 (-169,90) = false := by decide +kernel
example : isolated 71220624 2 (-169,90) = false := by decide +kernel
example : permitted 75497472 (-168,94) = false := by decide +kernel
example : permitted 75497472 (-168,93) = true := by decide +kernel
example : (profile ledger 71252643).length = 17 := by decide +kernel
example : (profile ledger 71252644).length = 18 := by decide +kernel
example : (profile ledger 71331190).length = 18 := by decide +kernel
example : (profile ledger 71331191).length = 17 := by decide +kernel
example : (profile ledger 75497472).length = 14 := by decide +kernel
'''


def axioms(stages):
    names = ['replay','endpoint','pose','coverage','quadrants','records','minimal','fixed',
             'forced','eighteen_required','final_profile','first_exit','northwest','probes',
             'ranks','phases','first_return','sample_total','hidden','guarded','clear',
             'growth','accepted','full','exit','fits','tally_step','tally_rank','unique',
             'all_guarded','stripe_zero','no_departure','exact_departures','summaries',
             'population','reduced','limits','possible','minimum_tiled','optimal_origins',
             'compatible','extendible','tables','edge_counts','basic','five_cells',
             'coupled','sum_lower','sample_moves','rigid','near_minimum','fixed_counts','probe_start','update','view_visits',
             'moves_needed','bridge_iff','verified','masked_iff','bridge_implies_masked',
             'approach_eq','remaining','partial_iff','remaining_visits','by_partial','terminal_exact']
    names += ['Incremental.at_prefix','Incremental.certify']
    names += ['Flux.'+n for n in ['shared','same','axes','turns','corner']]
    names += ['LLRRLLR.'+n for n in [
        'admissible','checked67108864','Trail.extend','transported','expanded','first','counts',
        'measured','profile_check','final_eq','eighteen_iff','columns']]
    names += [f'LLRRLLR.{k}{t}' for t in stages for k in ('stage','checked')]
    names = ['AtlasFrontier.GainSeventyTwo.'+n for n in names]
    names += ['AtlasFrontier.GainForty.Records.'+n for n in [
        'first_sound','Cover.cutoff','Scan.start','Scan.extend','Scan.finish','Cover.record_iff',
        'earlier','points_congr','check.at_prefix','check.fixed','check.forced']]
    check_axioms(HERE,['GainSeventyTwo'],names,example=EXAMPLES)
    print('Audited',len(names),'declarations.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    regenerate()
    run(HERE,'lake','build','GainSeventyTwo')
    stages = numerical(args.golly,args.forecast)
    axioms(stages)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GainSeventyTwo')
    print('LLRRLLR verified through 75,497,472 moves from blank. '
          '5,171,541 moves remain to the proposed 37-cell test.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--golly',type=Path,help='directory with run-<clock>/state.json files')
    parser.add_argument('--forecast',action='store_true',help='predict probe counts and compare both proposed tapes')
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
