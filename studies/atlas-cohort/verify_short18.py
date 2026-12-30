"""Check nine or eighteen new flexible paths and the 215- or 218-path census."""
import argparse
import csv
from hashlib import sha256
import json
from io import StringIO
from pathlib import Path
import re
import subprocess

import generate_short18 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate, compare


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of the gap case."""
    rows = []
    for n in (62,38,26,25,30,16):
        rows += records(f'short{n}-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short18' if combined else 'Short18.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short18.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(218 if combined else 215)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):117+int(combined),(1,0):84,(0,1):11,(0,2):2,(1,1):1+len(wraps)} or
            len(pairs)!=14+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print(len(rows),'records match the Lean export. Wrap and joint counts',sorted(out.items()))
    return rows


def stages(rows):
    """Use the absolute onsets to compute both waits, independently of delay."""
    waits = []
    for r in rows:
        a,t,b,p = [int(r[k]) for k in ('position','clock','rectangle','period')]
        if b-t!=int(r['delay']) or t<=a or b<t:
            raise ValueError('Reversed clocks or incorrect delay')
        waits.append((r['rule'],t-a,b-t,p))
    if (max(a for _,a,b,p in waits)!=1179 or max(b for _,a,b,p in waits)!=8418 or
            [(w,b) for w,a,b,p in waits if a==1179]!=[('LLLLLLLRRLLRRRL',0)] or
            [(w,a) for w,a,b,p in waits if b==8418]!=[('LLRRRLRRRLRLLLL',1)]):
        raise ValueError('Wrong wait extremes')
    counts = (sum(p<a+b for _,a,b,p in waits),sum(p<a for _,a,b,p in waits),
              sum(p<b for _,a,b,p in waits),sum(max(a,b)<=p<a+b for _,a,b,p in waits))
    if counts!=(30,5,14,11) or any(a>p and b>1 for _,a,b,p in waits):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def compare_golly(directory):
    """Decode the certified finite frames and compare complete bridge states."""
    word = 'LRLRRLRR'
    source = (gen.TARGET/(word+'.lean')).read_text()
    grid = re.search(r'def grid : Frame := ⟨([-0-9,]+)⟩',source)
    west,south,width,height,bits = map(int,grid[1].split(','))
    shots = re.findall(r'def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.([a-z]+),0x([a-f0-9]+)⟩',
                       source)
    steps = [int(s[0]) for s in shots]
    if (len(steps)!=136 or len(steps)!=source.count('def at') or
            steps!=sorted(set(steps)) or steps[-1]!=129338):
        raise ValueError('Incomplete LRLRRLRR checkpoint list')
    def canonical(state):
        return (json.dumps(state,sort_keys=True,separators=(',',':'))+'\n').encode()
    for t,x,y,heading,packed in shots:
        face = ('north','east','south','west').index(heading)
        board = int(packed,16)
        cells = []
        for i in range(width*height):
            symbol = board & ((1<<bits)-1)
            if symbol:
                cells.append([west+i%width,south+i//width,symbol])
            board >>= bits
        want = dict(format='turmite-golly-state-v1',rule=word,step=int(t),
                    head=[int(x),int(y),face,1],cells=cells)
        actual = canonical(json.loads((directory/f'run-{t}'/'state.json').read_text()))
        if board or actual!=canonical(want):
            raise ValueError('Golly mismatch at '+t)
    print(len(steps),'LRLRRLRR states match. Final SHA-256',sha256(actual).hexdigest())


def audit(pilot,fresh,atlas,checkout,combined,golly=None):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'Short18' if combined else 'Short18.Flexible'
    modules = ['Short18.Pilot'] if pilot else [module,'Short18.Rigid']
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short18PilotExport' if pilot else 'Short18Export','short18-verified.csv',
                  9 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    if pairs or out!=({(0,0):5,(1,0):4} if pilot else {(0,0):10,(1,0):8}):
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    examples = """
open AtlasFrontier.Short18 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LLRLRLLLRLLLLLL.band.word 145689 q v :=
  fun h => (by decide : ¬ (145690 ≤ 145689)) ((LLRLRLLLRLLLLLL.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLRLRLLLRLLLLLL.band.word 145690 q v :=
  (LLRLRLLLRLLLLLL.proved.any_rectangle _).mpr (by decide)
"""
    if not pilot:
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','recorded','regular','stable','permanent',
                  'no_pairs','counted','decomposition','included']
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','mem_rows','balance','interior',
                      'joint_wrap_iff','passing','only_gap','gap_in_sample']
        rigid = export('Rigid18Export','rigid18-verified.csv')
        validate(rigid,atlas=atlas,roster=[gen.rigid_input()])
        names += [rigid[0]['rule']+'.'+s for s in ('proved','rigid','no_alternative','clocks')]
        rows += rigid
        examples += """
example : ∃ q v, Good LLLLLLLRRLLRRRL.band.word 163225 q v :=
  (LLLLLLLRRLLRRRL.proved.any_rectangle _).mpr (by decide)
example : ¬ ∃ q v, Good LLRRLRRLRLR.band.word 1636999 q v :=
  fun h => (by decide : ¬ (1637000 ≤ 1636999)) ((LLRRLRRLRLR.clocks _).2.2.2.2.mp h)
"""
    check_axioms(HERE,modules,['AtlasFrontier.Short18.'+n for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    if golly:
        compare_golly(golly)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial nine')
    group.add_argument('--combined',action='store_true',help='include the 218-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    parser.add_argument('--golly',type=Path,help='LRLRRLRR bridge states under run-<step>/state.json')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined,args.golly)
