"""Recheck the blank LLRRLLR approach, the supplied terminal tape and all four clocks."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import generate_gain_finish as gen
from generate_sparse import snapshot
from verify_frontier import HERE, check_axioms, run
from verify_gain_only import atlas_check

CLOCKS = (80_669_024,80_669_025,80_669_075,80_669_123)
ENDPOINTS = (gen.START,gen.EXIT,80_667_751,80_668_927,gen.JOIN,
             80_668_995,80_669_007,gen.STOP,*CLOCKS)


def regenerate():
    actual = set(gen.OUT.glob('Block*.lean'))
    count = 0
    for path,source in gen.files():
        if source.encode() != path.read_bytes():
            raise ValueError('Regeneration differs at '+str(path))
        actual.discard(path)
        count += 1
    if count != 330 or actual:
        raise ValueError(f'Unexpected generated files {count}, extras {actual}')
    print('Matched all',count,'generated files.')


def comparisons(trace):
    """Both flanking comparisons fail, bounding the two short matches."""
    for i in range(18):
        x,y,h,a = trace[80_667_748+i]
        u,v,k,b = trace[80_668_924+i]
        same = (x,y)==(u,v)
        if same!=(1<=i<17) or (same and h==k)!=(2<=i<17):
            raise ValueError(f'Descent geometry at offset {i}')
        if same and (b!=a+1 or (gen.GAIN[a]==gen.GAIN[b])!=(2<=i<16)):
            raise ValueError(f'Descent phases or turns at offset {i}')
    for i in range(15):
        x,y,h,a = trace[80_668_999+i]
        u,v,k,b = trace[80_669_011+i]
        same = (x+u,y+v)==(-336,194)
        if same!=(1<=i<14) or (same and (h+2)%4==k)!=(2<=i<14):
            raise ValueError(f'Half-turn geometry at offset {i}')
        if same and (b==a or (gen.GAIN[a]==gen.GAIN[b])!=(2<=i<13)):
            raise ValueError(f'Half-turn phases or turns at offset {i}')


def history():
    """Trace single cells from blank independently of the packed tiles."""
    fixed = {(a,b) for a in range(-175,-168) for b in range(90,95)
             if b<=92 or b==93 and a>=-174 or b==94 and -173<=a<=-170}
    stripe = {(-168,j) for j in range(94,100)}
    tests = fixed|stripe
    x = y = h = 0
    board,log,trace = {},[],{}
    previous = 0
    for t in range(gen.STOP):
        if x<=-169 and y>=90 and (x,y) not in fixed:
            raise ValueError(f'Broken guard at {t}')
        if (x,y) in tests:
            if t>=gen.START:
                log.append((t,x,y))
            else:
                previous += 1
        if t<gen.EXIT and x>=200:
            raise ValueError(f'Earlier exit at {t}')
        c = board.get((x,y),0)
        if t>=80_667_748:
            trace[t] = x,y,h,c
        board[x,y] = (c+1)%7
        h = (h+(3 if gen.GAIN[c]=='L' else 1))&3
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    counts = Counter((a,b) for t,a,b in log)
    if (x,y,h)!=(-169,100,3) or counts.keys()!=tests or previous!=37 or len(log)!=194:
        raise ValueError('Unexpected head or probe counts')
    if any((counts[z],board[z])!=(3,3) for z in stripe):
        raise ValueError('Unexpected stripe counts or phases')
    if sum(counts[z] for z in fixed)!=176 or sum(t<gen.JOIN for t,a,b in log)!=149:
        raise ValueError('Unexpected subtotals')
    at_stop = {z:c for z,c in board.items() if c}
    for t in range(gen.STOP,80_669_026):
        c = board.get((x,y),0)
        trace[t] = x,y,h,c
        board[x,y] = (c+1)%7
        h = (h+(3 if gen.GAIN[c]=='L' else 1))&3
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    comparisons(trace)
    return log,at_stop


def golly_check(directory,t,head,tape):
    state = json.loads((directory/f'run-{t}'/'state.json').read_text())
    expected = dict(format='turmite-golly-state-v1',rule=gen.GAIN,step=t,
                    head=[*head,1],cells=[[u,v,c] for (u,v),c in tape.items()])
    def canonical(obj):
        return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    if canonical(state)!=canonical(expected):
        raise ValueError(f'Golly mismatch at {t}')
    print('Golly endpoint',t,sha256(canonical(state)).hexdigest())


def numerical(golly=None):
    log,board = history()
    entries = ','.join(f'({t-gen.START},({x},{y}))' for t,x,y in log)
    lines = ['import GainFinish',gen.SETTINGS,
             'open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier',
             'open AtlasFrontier.GainFinish.LLRRLLR',
             f'example : touches = [{entries}] := by decide +kernel']
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE,'c++','-std=c++17','-O3','replay_frontier.cpp','-o',exe)
        for t in ENDPOINTS:
            raw = subprocess.check_output([exe],input=f'{gen.GAIN} {t}\n'.encode())
            header,_,cells = raw.partition(b'\n')
            x,y,h,w,e,s,n = map(int,header.split())
            stride = e-w+1
            if len(cells)!=stride*(n-s+1):
                raise ValueError(f'Truncated tape at {t}')
            box = gen.SMALL if t<=gen.EXIT else gen.BOX
            if not (gen.inside(box,(w,s)) and gen.inside(box,(e,n))):
                raise ValueError(f'Previous write outside frame at {t}')
            tape = {(w+i%stride,s+i//stride):v for i,v in enumerate(cells) if v}
            if golly:
                golly_check(golly,t,(x,y,h),tape)
            if t==gen.STOP and tape!=board:
                raise ValueError('Approach tapes differ')
            def compare(name,frame,bits):
                value = snapshot(frame,bits,(x,y,h),tape,True)
                lines.append(f'example : {name} = ({value} : Snapshot) := by decide +kernel')
            if t<=gen.STOP:
                compare(f'at{t}',box,3)
            if t==gen.EXIT:
                compare(f'after{t}',gen.BOX,3)
            if t==gen.JOIN:
                compare('GainOnly.late',gen.BOX,4)
            if t==CLOCKS[2]:
                compare('GainOnly.atClock',gen.BOX,4)
            if t in CLOCKS:
                compare(f'GainOnly.point {t-gen.JOIN}',gen.BOX,4)
            print(t,(x,y,h),len(tape),'nonzero cells')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(lines)+'\n')
    print('The 194 departures and all twelve endpoint tapes agree.')
    return sorted({gen.EXIT,gen.JOIN,gen.STOP} | {u for t,x,y in log for u in (t,t+1)})


EXAMPLES = gen.SETTINGS+'''
open AtlasFrontier.GainFinish.LLRRLLR
example : permitted false (-169,90) = false := by decide +kernel
example : permitted false (-168,94) = false := by decide +kernel
example : permitted false (-168,99) = false := by decide +kernel
example : permitted false (-168,93) = true := by decide +kernel
example : permitted false (-168,100) = true := by decide +kernel
example : isolated true 2539477 1 (-169,92) = true := by decide +kernel
example : isolated true 2539477 1 (-170,92) = false := by decide +kernel
example : isolated true 2539477 2 (-169,92) = false := by decide +kernel
example : isolated true 2539476 1 (-169,92) = false := by decide +kernel
example : isolated false 2539476 2 (-169,92) = false := by decide +kernel
example : isolated true 5171539 1 (-168,99) = true := by decide +kernel
example : AtlasFrontier.GainTwentyFour.Columns.allow (-169,100) = false := by decide +kernel

open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier.GainFinish
open AtlasFrontier.GainTwentyFour.Columns (w)
example : let s := previous w ⟨(1,0),.east,fun _ => 0⟩
          s.cell = (0,0) ∧ s.heading = .north ∧ s.read = 6 := by decide +kernel
example : let s := previous w ⟨(1,0),.east,fun _ => 1⟩
          s.cell = (0,0) ∧ s.heading = .south ∧ s.read = 0 := by decide +kernel
example : let s := previous ⟨[.left],by decide⟩ ⟨(-1,0),.west,fun _ => 0⟩
          s.cell = (0,0) ∧ s.heading = .north ∧ s.read = 0 := by decide +kernel
example : around w grid initial grid initial 3 0 (fun _ _ _ => false) = true := by decide +kernel
example : around w grid initial grid initial 3 2 (fun i _ _ => decide (i < 2)) = true :=
  by decide +kernel
'''


def axioms(stages):
    if len(stages)!=230:
        raise ValueError('Unexpected number of stages')
    names = ['first_exit','replay','late','bridge','original_bridge','terminal','approach','representative',
             'partial_bridge','masked','arrival','verified','verified_by_probes','permitted_iff',
             'stop','probes','ranks','counts','fixed_counts','stripe_total','parallel_passes',
             'half_turn','rectangles','clocks','turns','north_gain','split_rank','counted_summary',
             'guard_limit','unique_stop','compare_sound','previous_step','previous_valid','step_previous','rewind_walk','walk_rewind',
             'rewind_iff','around_sound','recover','stripe_log','passes_iff','stripe_departures','rectangles_of',
             'representative_of']
    names += ['LLRRLLR.'+s for s in ['checked75497472','transported','expanded','aligned','unique']]
    names += ['LLRRLLR.Trail.'+s for s in ['extend','lift','guarded','probes','ranks',
                                           'all_ranks','counts','approach']]
    names += [f'LLRRLLR.row{j}' for j in range(0,400,8)]
    names += [f'LLRRLLR.{k}{t}' for t in stages for k in ('stage','checked')]
    names = ['AtlasFrontier.GainFinish.'+s for s in names]
    check_axioms(HERE,['GainFinish'],names,example=EXAMPLES)
    print('Audited',len(names),'declarations.')


def audit(args):
    if args.atlas:
        atlas_check(args.atlas)
    regenerate()
    run(HERE,'lake','build','GainFinish')
    stages = numerical(args.golly)
    axioms(stages)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GainFinish')
    print('LLRRLLR from blank. All four clocks verified at every positive multiple of 204.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--golly',type=Path,help='directory with run-<clock>/state.json files')
    parser.add_argument('--fresh',action='store_true',help='fresh kernel replay of the full closure')
    audit(parser.parse_args())
