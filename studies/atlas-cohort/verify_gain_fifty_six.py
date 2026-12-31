"""Audit the 58,720,256-move LLRRLLR prefix and its northwest record log."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_fifty_six as gen
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

CLOCKS = [gen.START,gen.EXIT,53_498_645,56_623_104,gen.TOUCH,gen.TOUCH+1,58_338_087,gen.STOP]
FORECAST = 67_108_864
SOUTH = 64_579_486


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
        if t == gen.EXIT and (x,y,face) != (34,176,0):
            raise ValueError('Unexpected first north exit')
        if t < SOUTH and not gen.inside(gen.BOX,(x,y)):
            raise ValueError('Unexpected early exit from expanded frame')
        if t == SOUTH and (x,y,face) != (43,-193,2):
            raise ValueError('Unexpected first south exit')
        if t == gen.TOUCH and board.get((x,y),0) != 0:
            raise ValueError('Nonzero sample on arrival')
        if t == gen.TOUCH+1 and ((x,y,face),board.get((-169,90))) != ((-169,89,2),1):
            raise ValueError('Unexpected sample departure')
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
                    12126,86,[(58337301,-169,90,3)],(44,42,0)):
                raise ValueError('Unexpected western history at 58,720,256')
            final = {z:u for z,u in board.items() if u}
            records = entries.copy()
    if forecast:
        if (west,len(entries),sample,(x,y,face)) != (
                20444,124,[(58337301,-169,90,3)],(34,-50,2)):
            raise ValueError('Unexpected forecast at 67,108,864')
        sizes = [width(entries[:i+1]) for i in range(len(entries))]
        high = [t for (t,_,_),k in zip(entries,sizes,strict=True) if k == max(sizes)]
        if (max(sizes),sizes[-1],high) != (15,13,[64517815,64560801,64560819]):
            raise ValueError('Unexpected single-prefix forecast')
        print('Numerical prediction only. South exit at 64,579,486. '
              '124 records, peak size 15 and final size 13. No new sample departures.')
    return final,records


def regenerate():
    actual = set(gen.OUT.glob('Block*.lean'))
    count = 0
    for path,source in gen.files():
        if source.encode() != path.read_bytes():
            raise ValueError('Regeneration differs at '+str(path))
        actual.discard(path)
        count += 1
    if count != 548 or actual:
        raise ValueError(f'Unexpected generated files: {count}, extras {actual}')
    print('Regeneration matched all', count, 'generated files.')


def documented(records):
    """Check the printed table, including the width right after each departure."""
    rows = []
    for i,(time,x,y) in enumerate(records,1):
        prefix = records[:i]
        rows.append(f'| {time:,} | −{-x} | {y} | {width(prefix)} |')
    note = (HERE/'GAIN-FIFTY-SIX.md').read_text()
    table = note.split('| Time | x | y | Sites |')[1].split('</details>')[0]
    if table.strip().splitlines()[1:] != rows:
        raise ValueError('Printed record table does not match the scan')


def numerical(golly=None,forecast=False):
    board,records = history(forecast)
    documented(records)
    record_list = ','.join(f'({t},({a},{b}))' for t,a,b in records)
    lines = ['import GainFiftySix.Profile',gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainFiftySix.LLRRLLR',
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
            if t == gen.TOUCH+1:
                def step(cutoff):
                    return (f'GuardedReplay.loop (permitted {cutoff}) grid (ant band) '
                            f'1 (MovingReplay.Cursor.start at{gen.TOUCH})')
                for cutoff in (gen.TOUCH-1,gen.TOUCH+1):
                    lines.append(f'example : {step(cutoff)} = none := by decide +kernel')
                lines.append(f'example : {step(gen.TOUCH)} = some at{t} := by decide +kernel')
            if t == gen.STOP:
                if (x,y,h,w,e,s,n,len(tape)) != (44,42,0,-182,191,-189,182,95277) or board != tape:
                    raise ValueError('Unexpected final bounds, head or tape')
                print('Nonzero cells at endpoint',len(tape))
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(lines)+'\n')
    print('All 86 records and eight full endpoint tapes agree.')
    return gen.stages(records)[1:]


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainFiftySix.LLRRLLR AtlasFrontier.GainForty.Records
example : check (-169) 13 ledger = false := by decide +kernel
example : verifyFirst 58338087 (-169) ledger = false := by decide +kernel
example : verifyFirst 58338088 (-169) ledger = true := by decide +kernel
example : permitted 58337300 (-169,90) = false := by decide +kernel
example : permitted 58337301 (-169,90) = true := by decide +kernel
example : permitted 58337302 (-169,90) = false := by decide +kernel
example : permitted 58337301 (-171,88) = false := by decide +kernel
example : permitted 58337309 (-171,88) = true := by decide +kernel
example : (profile ledger 58338087).length = 13 := by decide +kernel
example : (profile ledger 58338088).length = 14 := by decide +kernel
'''


def axioms(stages):
    names = ['replay','endpoint','pose','coverage','quadrants','records','minimal',
             'fixed','forced','fourteen_required','final_profile','first_exit','hit','turn',
             'once','sample_iff','rank','phase','guarded','clear','growth','accepted','full',
             'frozen','restricted','contact','isolated','single_rank','quadrant_rank',
             'quadrant_phase','probe_once','permission','constant_cutoff','exit','fits',
             'population','reduced','limits','possible','minimum_tiled','optimal_origins',
             'compatible','extendible','probe_start','update','view_visits','visits_needed',
             'bridge_iff','verified','masked_iff','bridge_implies_masked','approach_eq',
             'remaining','partial_iff','remaining_visits','by_partial','terminal_exact']
    names += ['LLRRLLR.'+n for n in [
        'admissible','checked50331648','transported','expanded','first','counts','top_record',
        'profile_check','final_eq','fourteen_iff','columns']]
    names += [f'LLRRLLR.{k}{t}' for t in stages for k in ('stage','checked')]
    names = ['AtlasFrontier.GainFiftySix.'+n for n in names]
    names += ['AtlasFrontier.GainForty.Records.'+n for n in [
        'first_sound','Cover.cutoff','Scan.start','Scan.extend','Scan.finish','Cover.record_iff',
        'earlier','points_congr','check.at_prefix','check.fixed','check.forced']]
    check_axioms(HERE,['GainFiftySix'],names,example=EXAMPLES)
    print('Audited',len(names),'declarations.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    regenerate()
    run(HERE,'lake','build','GainFiftySix')
    stages = numerical(args.golly,args.forecast)
    axioms(stages)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GainFiftySix')
    print('LLRRLLR verified through 58,720,256 moves from blank. '
          '21,948,757 moves remain to the proposed 37-cell test.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--golly',type=Path,help='directory with run-<clock>/state.json files')
    parser.add_argument('--forecast',action='store_true',help='predict further records to 67,108,864')
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
