"""Check 7 or 15 new flexible paths and the 396- or 400-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short2500 as gen
import generate_spatial2500 as sites
import generate_gap220 as gap
import scan_spatial400 as small
from verify_gaps import COMMON
from verify_twelve import ARCHIVE
from tempfile import TemporaryDirectory
from hashlib import sha256
import sys
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare as compare_regular


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of each interrupted case."""
    rows = []
    for n in (62,38,26,25,30,16,18,19,350,508,700):
        rows += records(f'short{n}-verified.csv')
    rows += records('short-million-verified.csv')
    rows += records('short1300-verified.csv')+records('short1600-verified.csv')
    rows += records('short2000-verified.csv')+new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short2500' if combined else 'Short2500.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short2500.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(400 if combined else 396)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    # 156 paths with changing boundaries have no paired slide. Two more in the 396 and four
    # in the 400 have both a changing boundary and one paired slide.
    totals = (sum(w*n for (w,p),n in out.items()),sum(p*n for (w,p),n in out.items()))
    if totals!=((160,24) if combined else (158,22)):
        raise ValueError('Incorrect changing boundaries or paired slides')
    if (out!={(0,0):220+2*int(combined),(1,0):156,(0,1):16,(0,2):2,(1,1):2+len(wraps)} or
            len(pairs)!=20+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print(len(rows),'records match the Lean export. Wrap and joint counts',sorted(out.items()))
    return rows


def stages(rows):
    """Use the absolute onsets to compute both waits, independently of delay."""
    minima = Counter(int(r['min_visits']) for r in rows)
    if minima!={1:311,2:71,3:12,4:4,5:1,10:1}:
        raise ValueError('Incorrect distribution of visit minima')
    print('Least visits by drift class across all 400 paths',sorted(minima.items()))
    waits = []
    for r in rows:
        a,t,b,p = [int(r[k]) for k in ('position','clock','rectangle','period')]
        if b-t!=int(r['delay']) or t<=a or b<t:
            raise ValueError('Reversed clocks or incorrect delay')
        waits.append((r['rule'],t-a,b-t,p))
    if (max(a for _,a,b,p in waits)!=1428 or max(b for _,a,b,p in waits)!=8418 or
            [(w,b) for w,a,b,p in waits if a==1428]!=[('LLRRLRRRLLLRRL',13)] or
            [(w,a) for w,a,b,p in waits if b==8418]!=[('LLRRRLRRRLRLLLL',1)]):
        raise ValueError('Wrong wait extremes')
    counts = (sum(p<a+b for _,a,b,p in waits),sum(p<a for _,a,b,p in waits),
              sum(p<b for _,a,b,p in waits),sum(max(a,b)<=p<a+b for _,a,b,p in waits))
    if (counts!=(48,7,23,18) or
            [z for z in waits if z[1]>z[3] and z[2]>1]!=[('LLLLLRRLRRLR',114,8,110)]):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428),('LRLRRLRRRLRRR',223,121,234),
            ('LLLRLLRLLRRLRRRR',173,140,176),('LLRLRLLLRLRLRR',222,628,356),
            ('LRLRLRRLLRLLRLLR',1200,1173,1234)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def compare(rows,checkout):
    """Use McNamara's archived decider on the printed rules and their mirrors."""
    if checkout is None:
        return
    regular = [r for r in rows if r['rule']!=gap.WORD]
    compare_regular(regular,checkout)
    count = sum(2*(int(r['delay'])+4) for r in regular)
    if len(regular)<len(rows):
        source = (checkout/ARCHIVE/'scripts/decide.py').read_bytes()
        if sha256(source).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
            raise ValueError('Unexpected archived checker')
        cases = []
        for m in (1,2,9,10,11,23):
            offsets = range(-1,224) if m==1 else [-1,0,1,2,87,88,219,220,221,222,223,439]
            tests = [(2261509+i,(m==1 and 2<=i<88) or (m<10 and i>=220) or i>=222)
                     for i in offsets]
            count += 2*len(tests)
            cases.append((m,tests))
        with TemporaryDirectory() as directory:
            Path(directory,'decide.py').write_bytes(source)
            run(directory,sys.executable,'-I','-B','-u','-c',COMMON+f"""
for m,tests in {cases!r}:
    test('{gap.WORD}',220*m,(-2*m,2*m),tests,(1,-1))
""")
    print('Confirmed external check for',count,'tests.')


def check_spatial(directory):
    """Recompute all profiles directly from the printed words and blank starts."""
    rows = small.scan(directory)
    if [{k:str(v) for k,v in r.items()} for r in rows]!=records('spatial400.csv'):
        raise ValueError('Spatial comparison mismatch')
    print('Spatial reductions in 400 blank walks',Counter(map(small.changes,rows)))


def regenerate(pilot):
    def matched(file,source):
        data = source.encode()
        if len(data)>=50*2**20 or file.read_bytes()!=data:
            raise ValueError('Oversize or changed certificate at '+str(file))
    for file,source in gen.files(pilot):
        matched(file,source)
    if not pilot:
        for file,source in gap.files():
            matched(file,source)
    table = {r['rule']:r for r in records('spatial400.csv')}
    for file,source,periods in sites.files(pilot):
        matched(file,source)
        row = table[file.stem.removeprefix('Sites')]
        if periods!=tuple(int(row[k]) for k in ('multiplicity','phases','forced')):
            raise ValueError('Inconsistent spatial proposal at '+str(file))


def audit(pilot,fresh,atlas,checkout,combined):
    regenerate(pilot)
    regular = gen.inputs(pilot)
    roster = list(regular)
    if not pilot:
        roster.insert(8,gap.first_claim(gap.data()))
    module = 'Short2500' if combined else 'Short2500.Flexible'
    modules = (['Short2500.Pilot']+['Short2500.Sites'+r['rule'] for r in regular]
               if pilot else ([module] if combined else [module,'Short2500.Profiles']))
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short2500PilotExport' if pilot else 'Short2500Export','short2500-verified.csv',
                  7 if pilot else None)
    validate(rows,atlas=atlas,roster=roster)
    out,pairs = measure(rows)
    expected = {(0,0):5,(1,0):2} if pilot else {(0,0):8,(1,0):6,(0,1):1}
    if pairs!=({} if pilot else {'LRRRRLRRRLLRR':[16]}) or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in regular]
    names += ['AtlasFrontier.Short700.Pieces.pieces','AtlasFrontier.Short700.Pieces.certify',
              'AtlasFrontier.LastFailure.Path.append']
    names += [r['rule']+'.'+s for r in regular for s in
              ('checked'+str(r['T']),'traced','evidence')]
    names += ['Sites.'+r['rule']+'.stages' for r in rows]
    examples = """
open AtlasFrontier.Short2500 AtlasFrontier.LastFailure AtlasFrontier.Short1600
example : ¬ ∃ q v, Good LRLRRLRLRLLLR.band.word 2097672 q v :=
  fun h => (by decide : ¬ (2097673 ≤ 2097672)) ((LRLRRLRLRLLLR.proved.any_rectangle _).mp h)
example : Spatial.Stages Sites.LLRRLLRRLLRLLLL.word (-1,0) 2 1 1 1 :=
  Sites.LLRRLLRRLLRLLLL.stages
"""
    if not pilot:
        check_spatial(atlas.parent if atlas else None)
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','cases_of_mem','new_pass','at16',
                  'before_pass','exceptions','ordinary','counted','not_last','decomposition',
                  'reached_once','spatial_order','spatial_reductions','every_profile','bound_counts','exclude',
                  'spectrum_of_supported','observed','update','exact_counts']
        names += [gap.WORD+'.'+n for n in ('checked2261509','traced','observations','classified',
                  'fits','table','runs','any_rectangle','passing','witnesses','exterior','solver','two_marks',
                  'multiples','schedule','exact_schedule','spectrum','interruption','unique_gap',
                  'permanent','common','last_change')]
        examples += """
open AtlasFrontier.Short2500.LLRLRLLLLRLRLR
example : Pass 9 2261729 := (exact_schedule 9 _ (by decide)).mpr (by decide)
example : ¬ Pass 10 2261729 :=
  fun hit => (by decide : ¬ ((10 = 1 ∧ 2261511 ≤ 2261729 ∧ 2261729 < 2261597) ∨
    (10 < 10 ∧ 2261729 ≤ 2261729) ∨ 2261731 ≤ 2261729))
    ((exact_schedule 10 2261729 (by decide)).mp hit)
"""
        if combined:
            stages(sample)
            names += ['extended','fresh_append','extrema','stages','both_long','visits',
                      'long_period','mem_rows','balance','interior','joint_wrap_iff','passing',
                      'interrupted','three','spatial_check','spatial','no_three']
    reports = [n if n.startswith('AtlasFrontier.') else 'AtlasFrontier.Short2500.'+n for n in names]
    check_axioms(HERE,modules,reports,examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial seven')
    group.add_argument('--combined',action='store_true',help='include the 400-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned data/highways.csv with adjacent shape files')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
