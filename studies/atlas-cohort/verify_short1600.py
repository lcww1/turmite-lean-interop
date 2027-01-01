"""Check 10 or 20 new flexible paths and the 364- or 368-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short1600 as gen
import generate_spatial1600 as sites
import scan_spatial368 as small
import scan_atlas_spatial as screen
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of each interrupted case."""
    rows = []
    for n in (62,38,26,25,30,16,18,19,350,508,700):
        rows += records(f'short{n}-verified.csv')
    rows += records('short-million-verified.csv')
    rows += records('short1300-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short1600' if combined else 'Short1600.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short1600.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(368 if combined else 364)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):204+2*int(combined),(1,0):141,(0,1):15,(0,2):2,(1,1):2+len(wraps)} or
            len(pairs)!=19+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print(len(rows),'records match the Lean export. Wrap and joint counts',sorted(out.items()))
    return rows


def stages(rows):
    """Use the absolute onsets to compute both waits, independently of delay."""
    minima = Counter(int(r['min_visits']) for r in rows)
    if minima!={1:290,2:61,3:11,4:4,5:1,10:1}:
        raise ValueError('Incorrect distribution of visit minima')
    print('Least visits by drift class across all 368 paths',sorted(minima.items()))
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
    if (counts!=(43,7,21,15) or
            [z for z in waits if z[1]>z[3] and z[2]>1]!=[('LLLLLRRLRRLR',114,8,110)]):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428),('LRLRRLRRRLRRR',223,121,234),
            ('LLLRLLRLLRRLRRRR',173,140,176),('LLRLRLLLRLRLRR',222,628,356)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def check_spatial(atlas):
    """Compare independently simulated departures with the proposed spectra."""
    rows = small.scan(atlas)
    def text(row):
        return {k:str(v) for k,v in row.items()}
    if list(map(text,rows))!=records('spatial368.csv'):
        raise ValueError('Spatial comparison mismatch')
    pairs = records('spatial-pairs.csv')
    if (len(pairs)!=10 or {r['rule'] for r in pairs if r['primitive']=='1'}!=
            set(sites.FRONTIERS)|{sites.SURVEY,'LLRL'}):
        raise ValueError('Changed primitive pair examples')
    if atlas:
        full = list(screen.scan(atlas))
        screen.audit(full)
        if [text(r) for r in full if len(small.changes(r))>=2]!=pairs:
            raise ValueError('Atlas scan pair mismatch')
        by_name = {r['rule']:r for r in full}
        for row in rows:
            r = by_name[row['rule']]
            if any(r[k]!=v for k,v in row.items() if k not in {'edges','positions'}):
                raise ValueError('Atlas block differs at '+r['rule'])
    print('Spatial reductions in 368 blank walks',Counter(map(small.changes,rows)))


def regenerate(pilot,directory):
    for file,source in gen.files(pilot):
        if len(source.encode())>=50*2**20 or file.read_bytes()!=source.encode():
            raise ValueError('Oversize or changed certificate at '+str(file))
    table = {r['rule']:r for r in records('spatial368.csv')+records('spatial-pairs.csv')}
    for file,source,periods in sites.files(None if pilot else directory,pilot):
        row = table[file.stem.removeprefix('Sites')]
        if (file.read_bytes()!=source.encode() or
                periods!=tuple(int(row[k]) for k in ('multiplicity','phases','forced'))):
            raise ValueError('Changed spatial proposal at '+str(file))


def audit(pilot,fresh,atlas,checkout,combined):
    directory = atlas.parent if atlas else None
    regenerate(pilot,directory)
    module = 'Short1600' if combined else 'Short1600.Flexible'
    modules = (['Short1600.Pilot']+['Short1600.Sites'+r['rule'] for r in gen.roster(True)]
               if pilot else [module])
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short1600PilotExport' if pilot else 'Short1600Export','short1600-verified.csv',
                  10 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):4,(1,0):6} if pilot else {(0,0):9,(1,0):9,(0,1):2}
    locations = {} if pilot else {'LLRRRLRRRRRLR':[133],'LLRRLRLRLLLRRL':[1418]}
    if pairs!=locations or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    names += ['Pieces.pieces','Pieces.certify','Path.append']
    names += [r['rule']+'.'+s for r in gen.inputs(pilot) if gen.split(r)
              for s in ('checked'+str(r['T']),'traced','evidence')]
    names += ['Spatial.'+s for s in (
        'move_add','Stable.multiple','Stable.reduce','characterize','clash','from_table',
        'perm','fixed_iff','allowed','phase','equal_levels','Stable.map','colours_iff',
        'phases_of_list','fixed_of_phases','full','least_of_counts','full_from_sites',
        'all_from_one','key_block','positions','ordered','stages_of_periods','Stages.triple')]
    names += ['Spatial.'+r['rule']+'.stages' for r in rows]
    examples = """
open AtlasFrontier.Short1600 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LLRRRLRRRLRLLL.band.word 1328506 q v :=
  fun h => (by decide : ¬ (1328507 ≤ 1328506)) ((LLRRRLRRRLRLLL.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLRRRLRRRLRLLL.band.word 1328507 q v :=
  (LLRRRLRRRLRLLL.proved.any_rectangle _).mpr (by decide)
example : Spatial.Stages Spatial.LLRLRRLRLLLRRL.word (1,1) 6 6 2 2 :=
  Spatial.LLRLRRLRLLLRRL.stages
"""
    if not pilot:
        check_spatial(directory)
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','recorded','at133','at1418','exceptions',
                  'stable','permanent','counted','after_pass','not_last','decomposition','included',
                  'double_reduction','distinguish','Stripe.cells','Stripe.law','spatial_order','spatial_reductions','every_profile']
        names += ['Spatial.'+w+'.stages' for w in sorted(set(sites.FRONTIERS)|{sites.SURVEY,'LLRL'})]
        examples += """
example : Spatial.Stages Spatial.LLRL.word (1,1) 4 2 1 1 := double_reduction.2
example (h : Spatial.LLRRRLLLRLLR.Hit) :
    Spatial.Stages Spatial.LLRRRLLLRLLR.word (1,1) 6 3 3 1 :=
  Spatial.LLRRRLLLRLLR.stages h
example : Spatial.Stages Spatial.LLRLRLLLLRLRLRRL.word (-1,1) 66 66 66 66 :=
  Spatial.LLRLRLLLLRLRLRRL.stages
"""
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows',
                      'balance','interior','joint_wrap_iff','passing','interrupted','both']
    def qualified(name):
        if name=='Path.append':
            return 'AtlasFrontier.LastFailure.Path.append'
        prefix = 'Short700' if name.startswith('Pieces.') else 'Short1600'
        return 'AtlasFrontier.'+prefix+'.'+name
    check_axioms(HERE,modules,[qualified(n) for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial ten')
    group.add_argument('--combined',action='store_true',help='include the 368-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned data/highways.csv with adjacent traces and shapes')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
