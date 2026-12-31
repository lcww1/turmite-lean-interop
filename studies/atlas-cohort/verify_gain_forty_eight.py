"""Audit the 50,331,648-move LLRRLLR prefix and its northwest record log."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_forty_eight as gen
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

CLOCKS = [gen.START, 42_081_990, 43_159_975, 43_190_867, 43_190_868, 47_185_920, gen.STOP]
FORECAST = 58_720_256


def history(forecast):
    """Independent single-cell simulator. Track the best height per cutoff."""
    board, best, entries, sample = {}, {}, [], []
    x = y = face = west = 0
    for t in range(FORECAST if forecast else gen.STOP):
        if gen.STOP <= t <= 53_490_032:
            if t < 53_490_032 and not gen.inside(gen.BOX,(x,y)):
                raise ValueError('Unexpected early north exit')
            if t == 53_490_032 and (x,y,face) != (34,176,0):
                raise ValueError('Unexpected first north exit')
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
            if (west,len(entries),sample,(x,y,face)) != (4118,55,[],(16,12,2)):
                raise ValueError('Unexpected western history at 50,331,648')
            final = {z:u for z,u in board.items() if u}
            records = entries.copy()
    if forecast:
        if (west,len(entries),sample,(x,y,face)) != (
                12126,86,[(58337301,-169,90,3)],(44,42,0)):
            raise ValueError('Unexpected forecast at 58,720,256')
        print('Numerical prediction only. North exit at 53,490,032. '
              '86 records and one northwest sample departure through 58,720,256.')
    return final,records


def regenerate():
    actual = set(gen.OUT.glob('Block*.lean'))
    count = 0
    for path,source in gen.files():
        if source.encode() != path.read_bytes():
            raise ValueError('Regeneration differs at '+str(path))
        actual.discard(path)
        count += 1
    if count != 559 or actual:
        raise ValueError(f'Unexpected generated files: {count}, extras {actual}')
    print('Regeneration matched all', count, 'generated files.')


def documented(records):
    """Check the printed table, including the width right after each departure."""
    rows = []
    for i,(time,x,y) in enumerate(records,1):
        prefix = records[:i]
        width = sum(all(a > u or b < v or (a,b) == (u,v) for _,a,b in prefix)
                    for _,u,v in prefix)
        rows.append(f'| {time:,} | −{-x} | {y} | {width} |')
    note = (HERE/'GAIN-FORTY-EIGHT.md').read_text()
    table = note.split('| Time | x | y | Sites |')[1].split('</details>')[0]
    if table.strip().splitlines()[1:] != rows:
        raise ValueError('Printed record table does not match the scan')


def numerical(golly=None,forecast=False):
    board,records = history(forecast)
    documented(records)
    record_list = ','.join(f'({t},({a},{b}))' for t,a,b in records)
    lines = ['import GainFortyEight.Profile',gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainFortyEight.LLRRLLR',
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
            if not (gen.inside(gen.BOX,(w,s)) and gen.inside(gen.BOX,(e,n))):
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
            value = '('+snapshot(gen.BOX,3,(x,y,h),tape,True)+' : Snapshot)'
            if t == 43_190_868:
                def step(begin):
                    return (f'GuardedReplay.loop (permitted {begin}) grid (ant band) '
                            '1 (MovingReplay.Cursor.start at43190867)')
                lines += [f'example : {step(43190845)} = none := by decide +kernel',
                          f'example : {step(43190867)} = some {value} := by decide +kernel']
            else:
                lines.append(f'example : at{t} = {value} := by decide +kernel')
            if t == gen.STOP:
                if (x,y,h,w,e,s,n,len(tape)) != (16,12,2,-178,189,-187,175,91119) or board != tape:
                    raise ValueError('Unexpected final bounds, head or tape')
                print('Nonzero cells at endpoint',len(tape))
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(lines)+'\n')
    print('All 55 records and seven full endpoint tapes agree.')
    return [t for t,_,_ in records if t > gen.START] + [gen.STOP]


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainFortyEight.LLRRLLR AtlasFrontier.GainForty.Records
example : check (-169) 8 ledger = false := by decide +kernel
example : verifyFirst 43190867 (-169) ledger = false := by decide +kernel
example : verifyFirst 43190868 (-169) ledger = true := by decide +kernel
example : permitted 42074112 (-169,45) = false := by decide +kernel
example : permitted 42081990 (-169,45) = true := by decide +kernel
example : permitted 50331648 (-169,85) = false := by decide +kernel
example : (profile ledger 43190867).length = 8 := by decide +kernel
example : (profile ledger 43190868).length = 9 := by decide +kernel
'''


def axioms(stages):
    names = ['replay','endpoint','pose','coverage','quadrants','records','minimal',
             'fixed','forced','nine_required','final_profile','height','sharp','unmarked',
             'guarded','clear','guarded_growth','full',
             'permission','current_final','fits','population','empty.off','reduced',
             'limits','possible','minimum_tiled','optimal_origins','compatible','extendible',
             'bridge_iff','verified','masked_iff','bridge_implies_masked',
             'approach_eq','remaining','partial_iff','by_partial','terminal_exact']
    names += ['LLRRLLR.'+n for n in [
        'admissible','checked42074112','first','counts','profile_check','final_eq','nine_iff','upper']]
    names += [f'LLRRLLR.{k}{t}' for t in stages for k in ('stage','checked')]
    names = ['AtlasFrontier.GainFortyEight.'+n for n in names]
    names += ['AtlasFrontier.GainForty.Records.'+n for n in [
        'first_sound','Cover.cutoff','Scan.start','Scan.extend','Scan.finish','Cover.record_iff',
        'earlier','points_congr','check.at_prefix','check.fixed','check.forced']]
    check_axioms(HERE,['GainFortyEight'],names,example=EXAMPLES)
    print('Audited',len(names),'declarations.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    regenerate()
    run(HERE,'lake','build','GainFortyEight')
    stages = numerical(args.golly,args.forecast)
    axioms(stages)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GainFortyEight')
    print('LLRRLLR verified through 50,331,648 moves from blank. '
          '30,337,365 moves remain to the proposed 37-cell test.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--golly',type=Path,help='directory with run-<clock>/state.json files')
    parser.add_argument('--forecast',action='store_true',help='predict further records to 58,720,256')
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
