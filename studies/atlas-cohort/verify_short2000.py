"""Check 7 or 17 new flexible paths and the 381- or 385-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short2000 as gen
import generate_spatial2000 as sites
import generate_triple2000 as triple
import generate_observed2000 as observed
import generate_entry2000 as entry
import scan_spatial385 as small
import scan_atlas_spatial as screen
from scan_spatial348 import departures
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
    rows += records('short1300-verified.csv')+records('short1600-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short2000' if combined else 'Short2000.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short2000.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(385 if combined else 381)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    # 150 paths with changing boundaries have no paired slide. Two more in the 381 and four
    # in the 385 have both a changing boundary and one paired slide.
    totals = (sum(w*n for (w,p),n in out.items()),sum(p*n for (w,p),n in out.items()))
    if totals!=((154,23) if combined else (152,21)):
        raise ValueError('Incorrect changing boundaries or paired slides')
    if (out!={(0,0):212+2*int(combined),(1,0):150,(0,1):15,(0,2):2,(1,1):2+len(wraps)} or
            len(pairs)!=19+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print(len(rows),'records match the Lean export. Wrap and joint counts',sorted(out.items()))
    return rows


def stages(rows):
    """Use the absolute onsets to compute both waits, independently of delay."""
    minima = Counter(int(r['min_visits']) for r in rows)
    if minima!={1:301,2:67,3:11,4:4,5:1,10:1}:
        raise ValueError('Incorrect distribution of visit minima')
    print('Least visits by drift class across all 385 paths',sorted(minima.items()))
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
    if (counts!=(46,7,22,17) or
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
    if list(map(text,rows))!=records('spatial385.csv'):
        raise ValueError('Spatial comparison mismatch')
    if atlas:
        full = list(screen.scan(atlas))
        screen.audit(full)
        retained = {r['rule'] for r in full if screen.factors(r['ordered'])>=3
                    and r['multiplicity']<r['ordered'] and screen.factors(r['multiplicity'])>=2}
        if retained!=triple.PINS:
            raise ValueError('Different remaining candidate set')
        survey = next(r for r in triple.rows(atlas) if r['rule']==triple.SURVEY)
        path = departures(triple.SURVEY,*triple.inputs(survey))
        if [(int(z.real),int(z.imag)) for z in path]!=triple.block(atlas,survey):
            raise ValueError('Survey block differs from the numerical blank walk')
        print('Numerical blank replay agrees on all',len(path),'departures of',triple.SURVEY)
        by_name = {r['rule']:r for r in full}
        for row in rows:
            r = by_name[row['rule']]
            if any(r[k]!=v for k,v in row.items() if k not in {'edges','positions'}):
                raise ValueError('Atlas block differs at '+r['rule'])
    print('Spatial reductions in 385 blank walks',Counter(map(small.changes,rows)))


def regenerate(pilot):
    for file,source in gen.files(pilot):
        if len(source.encode())>=50*2**20 or file.read_bytes()!=source.encode():
            raise ValueError('Oversize or changed certificate at '+str(file))
    table = {r['rule']:r for r in records('spatial385.csv')}
    for file,source,periods in sites.files(pilot):
        row = table[file.stem.removeprefix('Sites')]
        if (file.read_bytes()!=source.encode() or
                periods!=tuple(int(row[k]) for k in ('multiplicity','phases','forced'))):
            raise ValueError('Changed spatial proposal at '+str(file))


def check_screen(atlas):
    for file,source in [*triple.files(atlas),*observed.files(atlas),*entry.files(atlas)]:
        if file.read_bytes()!=source.encode():
            raise ValueError('Changed screen proposal at '+str(file))


def audit(pilot,fresh,atlas,checkout,combined):
    directory = atlas.parent if atlas else None
    regenerate(pilot)
    if not pilot and directory:
        check_screen(directory)
    module = 'Short2000' if combined else 'Short2000.Flexible'
    modules = (['Short2000.Pilot']+['Short2000.Sites'+r['rule'] for r in gen.roster(True)]
               if pilot else [module])
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short2000PilotExport' if pilot else 'Short2000Export','short2000-verified.csv',
                  7 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):4,(1,0):3} if pilot else {(0,0):8,(1,0):9}
    if pairs or out!=expected:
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
    names += ['Sites.'+r['rule']+'.stages' for r in rows]
    examples = """
open AtlasFrontier.Short2000 AtlasFrontier.LastFailure AtlasFrontier.Short1600
example : ¬ ∃ q v, Good LLLLRRRRLRLLRRLL.band.word 1642696 q v :=
  fun h => (by decide : ¬ (1642697 ≤ 1642696)) ((LLLLRRRRLRLLRRLL.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLLLRRRRLRLLRRLL.band.word 1642697 q v :=
  (LLLLRRRRLRLLRRLL.proved.any_rectangle _).mpr (by decide)
example : Spatial.Stages Sites.LLRLLLLRLLRLLRR.word (1,1) 6 3 3 3 :=
  Sites.LLRLLLLRLLRLLRR.stages
"""
    if not pilot:
        check_spatial(directory)
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','recorded','clean',
                  'stable','permanent','counted','not_last','decomposition','included',
                  'spatial_order','spatial_reductions','every_profile','no_triple']
        names += ['Triple.'+n for n in ('small_chain','arithmetic','size','endpoint','distinct',
                  'counts','late','along_iff','along_counts','checked','small_rows','trial_rows',
                  'trial_stages','remaining','stable_gcd','along_exact','measured','Bound.exact',
                  'direct_size','direct_counts','Prepared.exact','partition')]
        names += ['Triple.Entrances.'+w+'.observed' for w in sorted(entry.FRONTIERS)]
        names += ['Triple.Proofs.'+w+'.observed' for w in sorted(observed.KNOWN)]
        names += ['Triple.'+w+'.excluded' for w in sorted(triple.PINS)]
        examples += """
example : Triple.Excluded Triple.LLLLLLLRRRRRRRL.word (-1,-1) 30 :=
  Triple.LLLLLLLRRRRRRRL.excluded
example (h : Triple.LLLLRLLLLLRLLRLR.Hit) :
    Triple.Excluded Triple.LLLLRLLLLLRLLRLR.word (-1,1) 18 :=
  Triple.LLLLRLLLLLRLLRLR.excluded h
example : Spatial.Stages Sites.LLRLRRLRLLLRRLL.word (1,1) 6 6 2 2 :=
  Sites.LLRLRRLRLLLRRLL.stages
"""
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows',
                      'balance','interior','joint_wrap_iff','passing','interrupted','both',
                      'spatial_check','spatial','no_three']
            names += ['Triple.'+n for n in ('spectrum','spectra','Quotient.chain','no_three',
                      'late_phases','late_features','phases_iff','forced_iff','levels_iff',
                      'levels_halfplane','screen_sound')]
    def qualified(name):
        if name=='Path.append':
            return 'AtlasFrontier.LastFailure.Path.append'
        if name.startswith('Spatial.'):
            return 'AtlasFrontier.Short1600.'+name
        prefix = 'Short700' if name.startswith('Pieces.') else 'Short2000'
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
    group.add_argument('--pilot',action='store_true',help='only the initial seven')
    group.add_argument('--combined',action='store_true',help='include the 385-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned data/highways.csv with adjacent traces and shapes')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
