"""Audit the 67,108,864-move LLRRLLR prefix and its northwest record log."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_sixty_four as gen
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

CLOCKS = [gen.START,62_909_445,64_517_815,64_560_819,64_560_868,64_561_057,gen.EXIT,gen.STOP]
FORECAST = 75_497_472
WEST = 71_175_133


def width(prefix):
    """Count the maximal elements at a single horizon."""
    return sum(all(a > x or b < y or (a,b) == (x,y) for _,a,b in prefix)
               for _,x,y in prefix)


def history(forecast):
    """Independent single-cell simulator. Track the best height per cutoff."""
    board, best, entries, sample = {}, {}, [], []
    x = y = face = west = 0
    for t in range(FORECAST if forecast else gen.STOP):
        if t < gen.EXIT and not gen.inside(gen.SMALL,(x,y)):
            raise ValueError('Unexpected early exit')
        if t == gen.EXIT and (x,y,face) != (43,-193,2):
            raise ValueError('Unexpected first south exit')
        if t < WEST and not gen.inside(gen.BOX,(x,y)):
            raise ValueError('Unexpected early exit from expanded frame')
        if t == WEST and (x,y,face) != (-185,38,3):
            raise ValueError('Unexpected first west exit')
        if x == -168 and 94 <= y <= 99:
            raise ValueError(f'Stripe departure at {t}')
        if x <= gen.CUT:
            west += 1
            if y >= 90:
                sample.append((t,x,y,face))
            if x not in best or best[x] < y:
                entries.append((t,x,y))
                for a in range(x,gen.CUT+1):
                    best[a] = max(y,best.get(a,y))
        u = board.get((x,y),0)
        face = (face + (3 if gen.GAIN[u] == 'L' else 1)) & 3
        board[x,y] = (u+1) % len(gen.GAIN)
        x += (0,1,0,-1)[face]
        y += (1,0,-1,0)[face]
        if t+1 == gen.STOP:
            if (west,len(entries),sample,(x,y,face)) != (
                    20444,124,[(58337301,-169,90,3)],(34,-50,2)):
                raise ValueError('Unexpected western history at 67,108,864')
            final = {z:u for z,u in board.items() if u}
            records = entries.copy()
    if forecast:
        if (west,len(entries),(x,y,face)) != (42996,192,(2,-18,2)):
            raise ValueError('Unexpected forecast at 75,497,472')
        sizes = [width(entries[:i+1]) for i in range(len(entries))]
        high = [t for (t,_,_),k in zip(entries,sizes,strict=True) if k == max(sizes)]
        if (max(sizes),sizes[-1],high) != (18,14,[71252643,71252675]):
            raise ValueError('Unexpected single-prefix forecast')
        counts = {}
        for t,a,b,_ in sample:
            if not (-175 <= a <= -169 and 90 <= b <= 92):
                raise ValueError(f'Off-sample departure at {t}')
            counts[a,b] = counts.get((a,b),0)+1
        invisible = {z:c for z,c in counts.items() if board.get(z,0) == 0}
        if (sample[1],len(sample),len(counts),invisible) != (
                (71220625,-169,90,3),37,12,{(-169,90):7,(-170,90):7}):
            raise ValueError('Unexpected sample forecast')
        print('Numerical prediction only. West exit at 71,175,133. '
              '192 records, peak size 18 and final size 14. '
              'The first sample return at 71,220,625 is absent from the record log. '
              'Two sites have seven departures and phase zero.')
    return final,records


def regenerate():
    actual = set(gen.OUT.glob('Block*.lean'))
    count = 0
    for path,source in gen.files():
        if source.encode() != path.read_bytes():
            raise ValueError('Regeneration differs at '+str(path))
        actual.discard(path)
        count += 1
    if count != 554 or actual:
        raise ValueError(f'Unexpected generated files: {count}, extras {actual}')
    print('Regeneration matched all', count, 'generated files.')


def documented(records):
    """Check the printed table, including the width right after each departure."""
    rows = []
    for i,(time,x,y) in enumerate(records,1):
        prefix = records[:i]
        rows.append(f'| {time:,} | −{-x} | {y} | {width(prefix)} |')
    note = (HERE/'GAIN-SIXTY-FOUR.md').read_text()
    table = note.split('| Time | x | y | Sites |')[1].split('</details>')[0]
    if table.strip().splitlines()[1:] != rows:
        raise ValueError('Printed record table does not match the scan')


def numerical(golly=None,forecast=False):
    board,records = history(forecast)
    documented(records)
    record_list = ','.join(f'({t},({a},{b}))' for t,a,b in records)
    lines = ['import GainSixtyFour.Profile',gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainSixtyFour.LLRRLLR',
             'open AtlasFrontier.LastFailure.LLRRLLR (band)',
             f'example : ledger = [{record_list}] := by decide +kernel']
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
                if (x,y,h,w,e,s,n,len(tape)) != (34,-50,2,-184,194,-193,184,98441) or board != tape:
                    raise ValueError('Unexpected final bounds, head or tape')
                print('Nonzero cells at endpoint',len(tape))
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(lines)+'\n')
    print('All 124 records and eight full endpoint tapes agree.')
    return gen.stages(records)[1:]


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainSixtyFour.LLRRLLR AtlasFrontier.GainForty.Records
example : check (-169) 14 ledger = false := by decide +kernel
example : verifyFirst 64561057 (-169) ledger = false := by decide +kernel
example : verifyFirst 64561058 (-169) ledger = true := by decide +kernel
example : permitted 64517814 (-184,35) = false := by decide +kernel
example : permitted 64517815 (-184,35) = true := by decide +kernel
example : permitted 67108864 (-169,90) = false := by decide +kernel
example : permitted 67108864 (-168,94) = false := by decide +kernel
example : permitted 67108864 (-168,93) = true := by decide +kernel
example : (profile ledger 64517815).length = 14 := by decide +kernel
example : (profile ledger 64517816).length = 15 := by decide +kernel
example : (profile ledger 64560868).length = 15 := by decide +kernel
example : (profile ledger 64560869).length < 15 := by decide +kernel
example : (profile ledger 67108864).length = 13 := by decide +kernel
'''


def axioms(stages):
    names = ['replay','endpoint','pose','coverage','quadrants','records','minimal','fixed',
             'forced','fifteen_required','final_profile','first_exit','before_exit','quiet',
             'once','sample_iff','probe_history','guarded','clear','growth','accepted','full',
             'from_segment','safe','all_guarded','once_of_quiet','stable','exit','fits',
             'population','reduced','limits','possible','minimum_tiled','optimal_origins',
             'compatible','extendible','wrap','six_wraps','zero_rank','sample_moves',
             'continue_state','skip','resume','skip_probes','moves_needed',
             'bridge_iff','verified','masked_iff','bridge_implies_masked','approach_eq',
             'remaining','partial_iff','remaining_visits','by_partial','terminal_exact']
    names += ['Axis.'+n for n in ['alternates','balance','off','neighbours']]
    names += ['LLRRLLR.'+n for n in [
        'admissible','checked58720256','transported','expanded','first','counts','restricted',
        'profile_check','final_eq','fifteen_iff','columns']]
    names += [f'LLRRLLR.{k}{t}' for t in stages for k in ('stage','checked')]
    names = ['AtlasFrontier.GainSixtyFour.'+n for n in names]
    names += ['AtlasFrontier.GainForty.Records.'+n for n in [
        'first_sound','Cover.cutoff','Scan.start','Scan.extend','Scan.finish','Cover.record_iff',
        'earlier','points_congr','check.at_prefix','check.fixed','check.forced']]
    check_axioms(HERE,['GainSixtyFour'],names,example=EXAMPLES)
    print('Audited',len(names),'declarations.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    regenerate()
    run(HERE,'lake','build','GainSixtyFour')
    stages = numerical(args.golly,args.forecast)
    axioms(stages)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GainSixtyFour')
    print('LLRRLLR verified through 67,108,864 moves from blank. '
          '13,560,149 moves remain to the proposed 37-cell test.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--golly',type=Path,help='directory with run-<clock>/state.json files')
    parser.add_argument('--forecast',action='store_true',help='predict further records to 75,497,472')
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
