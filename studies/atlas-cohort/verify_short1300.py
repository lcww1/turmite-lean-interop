"""Check 9 or 17 new flexible paths and the 344- or 348-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short1300 as gen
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
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short1300' if combined else 'Short1300.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short1300.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(348 if combined else 344)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):195+2*int(combined),(1,0):132,(0,1):13,(0,2):2,(1,1):2+len(wraps)} or
            len(pairs)!=17+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print(len(rows),'records match the Lean export. Wrap and joint counts',sorted(out.items()))
    return rows


def stages(rows):
    """Use the absolute onsets to compute both waits, independently of delay."""
    minima = Counter(int(r['min_visits']) for r in rows)
    if minima!={1:278,2:55,3:10,4:3,5:1,10:1}:
        raise ValueError('Incorrect distribution of visit minima')
    print('Least visits by drift class across all 348 paths',sorted(minima.items()))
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
    if (counts!=(39,7,18,14) or
            [z for z in waits if z[1]>z[3] and z[2]>1]!=[('LLLLLRRLRRLR',114,8,110)]):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428),('LRLRRLRRRLRRR',223,121,234),
            ('LLLRLLRLLRRLRRRR',173,140,176),('LLRLRLLLRLRLRR',222,628,356)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def verify_choices():
    """Independently replay both paths, check spatial periods and use every allowed phase."""
    from math import gcd, prod
    for w,t,p,v,c,threshold,sizes,digits,least in [
            ('LRLRLRLRRRRRRRLR',1099006,27528,24+78j,9,9,{5:376,4:492,3:476,2:1249,1:1297},1163,6),
            ('LLLLLRRRRRRRLL',1174838,28224,-60+60j,5,6,{7:27,6:27,5:57,4:63,3:15,1:1068},129,20)]:
        period = gcd(int(v.real),int(v.imag))
        prim = v/period
        width = abs(int(v.real))
        def key(z):
            return z-(int(z.real)//width)*(v if v.real>0 else -v)
        freq = Counter()
        blank = {}
        z,d = 0j,1j
        for j in range(t+p):
            if t<=j:
                freq[key(z)] += 1
            a = blank.get(z,0)
            blank[z] = (a+1)%len(w)
            d *= 1j if w[a]=='L' else -1j
            z += d
        phases = {k:tuple(i for i in range(len(w))
                         if all(w[j%len(w)]==w[(i+j)%len(w)] for j in range(n)))
                  for k,n in freq.items()}
        fixed = {k for k,opts in phases.items() if opts==(0,)}
        total = prod(map(len,phases.values()))
        if (Counter(map(len,phases.values()))!=sizes or len(str(total))!=digits or
                fixed!={k for k,n in freq.items() if n>=threshold}):
            raise ValueError('Incorrect packet alphabet or threshold')
        for n in range(1,period+1):
            shift = n*prim
            marker = {key(k+shift) for k in fixed}
            colours = {key(k+shift):o for k,o in phases.items()}
            counts = {key(k+shift):a for k,a in freq.items()}
            if any(result!=(n%least==0) for result in
                   (marker==fixed,colours==phases,counts==freq)):
                raise ValueError('Incorrect spatial period')
        if period==6:
            witness = [freq[complex(1+4*j,-38+13*j)] for j in range(6)]
            if witness!=[1,6,7,8,9,4]:
                raise ValueError('Incorrect oblique witness')
        else:
            if ([j for j in range(60) if complex(j,60-j) not in fixed]!=[0,20,40] or
                    total!=(7**9*6**9*5**19*4**21*3**5)**3):
                raise ValueError('Incorrect three-copy factorisation')
        # Rotate through all symbols of every class on successive physical sections.
        copies = max(sizes)
        sites = {k+(c+i)*v:n for k,n in freq.items() for i in range(copies)}
        paint = {k+(c+i)*v:opts[i%len(opts)] for k,opts in phases.items() for i in range(copies)}
        if len(paint)!=copies*len(freq) or sites.keys()!=paint.keys():
            raise ValueError('Colliding section addresses')
        seen = Counter()
        blank = {}
        z,d = 0j,1j
        for j in range(t+(c+copies+2)*p):
            if z in sites:
                seen[z] += 1
            a,b = blank.get(z,0),paint.get(z,0)
            if w[a]!=w[b]:
                raise ValueError('Changed trajectory at '+str(j))
            blank[z] = (a+1)%len(w)
            paint[z] = (b+1)%len(w)
            d *= 1j if w[a]=='L' else -1j
            z += d
        if seen!=sites:
            raise ValueError('Wrong measured visit counts')
        print(w, 'all choices preserve the blank walk for',j+1,'steps at',len(sites),
              'sites, least spatial period',least,'of',period)


def audit(pilot,fresh,atlas,checkout,combined):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'Short1300' if combined else 'Short1300.Flexible'
    modules = ['Short1300.Pilot' if pilot else module]
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short1300PilotExport' if pilot else 'Short1300Export','short1300-verified.csv',
                  9 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):8 if pilot else 12,(1,0):1 if pilot else 5}
    if pairs or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    names += ['Pieces.pieces','Pieces.certify','Path.append']
    names += [r['rule']+'.'+s for r in rows if r['rule'] in gen.SPLIT
              for s in ('leg0_sound','checked'+r['clock'])]
    names += [r['rule']+'.'+s for r in rows if int(r['period'])>=2000
              for s in ('traced','evidence')]
    examples = """
open AtlasFrontier.Short1300 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LRLRLRLRRRRRRRLR.band.word 1099359 q v :=
  fun h => (by decide : ¬ (1099360 ≤ 1099359)) ((LRLRLRLRRRRRRRLR.proved.any_rectangle _).mp h)
example : ∃ q v, Good LRLRLRLRRRRRRRLR.band.word 1099360 q v :=
  (LRLRLRLRRRRRRRLR.proved.any_rectangle _).mpr (by decide)
"""
    if not pilot:
        verify_choices()
        sample = cumulative(rows,combined)
        names += ['roster','census','unique_append','combined','longest','recorded','clean','stable',
                  'permanent','counted','not_last','decomposition','included']
        names += ['Columns.'+s for s in ('check','split','all')]
        names += ['Packets.'+s for s in ('distinct','length','nodup','mem','Census.count',
                  'Census.present','Census.row','Census.lift','Census.legal','Census.eq',
                  'Census.image','Census.aligned','Census.spectrum')]
        names += ['Mask.'+s for s in ('available_iff','fixed_iff','marked_iff','phases_at',
                  'lookup','PalettePeriod.forced','beyond_move','palette','Period.multiple','exact_period')]
        names += ['Mask.'+s for s in ('Down.high','Down.translate','eventual','transfer','period_iff',
                  'palette_iff','visits_iff','visits_palette','counts_equal','whole')]
        for prefix in ('OneMask','OnePalette','TwoPalettes'):
            names += [prefix+'.'+s for s in ('down','exact_keys','address','test','every','visits')]
        names += ['OneMask.mask','OneMask.phases','OnePalette.palette','OnePalette.masks',
                  'TwoPalettes.profile','TwoPalettes.mask','TwoPalettes.physical','TwoPalettes.phases']
        for prefix in ('Oblique','Diagonal'):
            names += [prefix+'.'+s for s in ('digits','shape','bins','choices','threshold','freedom',
                      'representative','count','residue','period_of','line_counts','law','period','phase_period','visit_period',
                      'strip','ready','keys_eq','census','visits','permitted','image','spectrum','code')]
        names += ['Oblique.ray']+['Diagonal.'+s for s in
                  ('copies','cube','reduced','address','reduce','line','invariant')]
        examples += """
example : Mask.Period TwoPalettes.w (-1,-1) 1 := TwoPalettes.every 1
example : ¬ Mask.PalettePeriod TwoPalettes.w (-1,-1) 1 :=
  fun h => (by decide : ¬ (2 ∣ 1)) ((TwoPalettes.phases 1).mp h)
example : Mask.PalettePeriod OnePalette.w (1,1) 1 := OnePalette.every 1
example : ¬ Mask.VisitPeriod OnePalette.w (1,1) 1 :=
  fun h => (by decide : ¬ (2 ∣ 1)) ((OnePalette.visits 1).mp h)
example : ¬ Mask.Period Oblique.word (4,13) 3 :=
  fun h => (by decide : ¬ (6 ∣ 3)) ((Oblique.period 3).mp h)
example : Mask.PalettePeriod Diagonal.word (-1,1) 20 :=
  (Diagonal.phase_period 20).mpr (by decide)
"""
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows',
                      'balance','interior','joint_wrap_iff','passing','interrupted','both']
    def qualified(name):
        if name=='Path.append':
            return 'AtlasFrontier.LastFailure.Path.append'
        prefix = 'Short700' if name.startswith(('Pieces.','Packets.','Columns.')) else 'Short1300'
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
    group.add_argument('--pilot',action='store_true',help='only the initial nine')
    group.add_argument('--combined',action='store_true',help='include the 348-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
