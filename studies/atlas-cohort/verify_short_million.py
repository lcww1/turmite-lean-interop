"""Check 9 or 20 new flexible paths and the 327- or 331-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short_million as gen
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
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'ShortMillion' if combined else 'ShortMillion.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.ShortMillion.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(331 if combined else 327)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):183+2*int(combined),(1,0):127,(0,1):13,(0,2):2,(1,1):2+len(wraps)} or
            len(pairs)!=17+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print(len(rows),'records match the Lean export. Wrap and joint counts',sorted(out.items()))
    return rows


def stages(rows):
    """Use the absolute onsets to compute both waits, independently of delay."""
    minima = Counter(int(r['min_visits']) for r in rows)
    if minima!={1:265,2:52,3:9,4:3,5:1,10:1}:
        raise ValueError('Incorrect distribution of visit minima')
    print('Least visits by drift class across all 331 paths',sorted(minima.items()))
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
    """Compute frequencies from scratch, then test every permitted symbol at each class."""
    from math import prod
    w,t,p,v = 'LLLLLLRRLRRRRRLL',712770,18996,42-42j
    freq = Counter()
    base = {}
    z,d = 0j,1j
    for j in range(t+p):
        if t<=j:
            n = int(z.real)//42
            freq[z-n*v] += 1
        a = base.get(z,0)
        base[z] = (a+1)%16
        d *= 1j if w[a]=='L' else -1j
        z += d
    phases = {k:tuple(i for i in range(16)
                     if all(w[j%16]==w[(i+j)%16] for j in range(n)))
              for k,n in freq.items()}
    sizes = Counter(map(len,phases.values()))
    total = prod(map(len,phases.values()))
    if (len(freq)!=920 or sizes!={9:25,7:37,6:20,5:33,4:8,3:28,1:769} or
            total!=9**25*7**37*6**20*5**33*4**8*3**28 or len(str(total))!=112):
        raise ValueError('Incorrect packet alphabet')
    # Check coverage in physical coordinates and the odd/even colour lists.
    for x in range(42):
        for q in range(-33,-15):
            opts = (0,)
            if q==-16:
                opts = (0,1,2,3,4,14,15) if x%2 else (0,1,2,14,15)
            if q==-17 and x%2:
                opts = (0,14,15)
            if phases[complex(x,q-x)]!=opts:
                raise ValueError('Incorrect diagonal colours')
    for lo,hi,expected in [(-44,-34,(164,1355,88)),(-33,-18,(672,17242,0)),
                           (-17,-16,(84,399,63))]:
        sites = [k for k in freq if lo<=k.real+k.imag<=hi]
        if (len(sites),sum(freq[k] for k in sites),
                sum(len(phases[k])>1 for k in sites))!=expected:
            raise ValueError('Wrong diagonal totals')
    # Rotate through each class's available symbols on nine consecutive sections.
    paint = {k+(5+i)*v:opts[i%len(opts)] for k,opts in phases.items() for i in range(9)}
    # The square-index board has only four marks in the range reached here.
    marked = {complex(211,-227)+n*n*v:1 for n in range(4)}
    marks = set(marked)
    sites = set(paint)|marks
    seen = Counter()
    if len(paint)!=9*920:
        raise ValueError('Colliding section addresses')
    blank = {}
    z,d = 0j,1j
    for j in range(t+14*p):
        if z in sites:
            seen[z] += 1
        a,b = blank.get(z,0),paint.get(z,0)
        c = marked.get(z,0)
        if w[a]!=w[b] or w[c]!=w[a]:
            raise ValueError('Changed trajectory at '+str(j))
        if z.real>=211+42*16:
            raise ValueError('A further mark might be needed')
        marked[z] = (c+1)%16
        blank[z] = (a+1)%16
        paint[z] = (b+1)%16
        d *= 1j if w[a]=='L' else -1j
        z += d
    if any(seen[k+(5+i)*v]!=n for k,n in freq.items() for i in range(9)):
        raise ValueError('Wrong measured visit count')
    if any(seen[z]!=2 for z in marks):
        raise ValueError('Wrong square-index visit count')
    print('All per-class choices and the marked example reproduce the blank walk over',j+1,'steps.')
    print('Packet alphabet sizes by class',sorted(sizes.items()))


def audit(pilot,fresh,atlas,checkout,combined):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'ShortMillion' if combined else 'ShortMillion.Flexible'
    modules = ['ShortMillion.Pilot' if pilot else module]
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('ShortMillionPilotExport' if pilot else 'ShortMillionExport','short-million-verified.csv',
                  9 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):6 if pilot else 13,(1,0):3 if pilot else 7}
    if pairs or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    names += ['Pieces.pieces','Pieces.certify']
    names += [r['rule']+'.'+s for r in rows if int(r['period'])>=2000
              for s in ('traced','evidence')]
    examples = """
open AtlasFrontier.ShortMillion AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LLLLLLRRLRRRRRLL.band.word 712782 q v :=
  fun h => (by decide : ¬ (712783 ≤ 712782)) ((LLLLLLRRLRRRRRLL.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLLLLLRRLRRRRRLL.band.word 712783 q v :=
  (LLLLLLRRLRRRRRLL.proved.any_rectangle _).mpr (by decide)
"""
    if not pilot:
        verify_choices()
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','recorded','clean','stable',
                  'permanent','counted','not_last','decomposition','included']
        names += ['LLLRLLLLRLRLRLL.'+s for s in ('north','south','intervals')]
        names += ['Columns.'+s for s in ('check','split','all')]
        names += ['Packets.'+s for s in ('distinct','length','nodup','mem','Census.count',
                  'Census.present','Census.row','Census.lift','Census.legal','Census.eq',
                  'Census.image','Census.aligned','Census.spectrum')]
        names += ['Profile.'+s for s in ('digits','shape','bins','choices','freedom',
                  'representative','count','bands','factors','filled','coverage','diagonal','forced','paint_iff',
                  'edge_at','edge_follows','edge_spectrum','mark_iff','support','squares','strip','ready',
                  'keys_eq','census','visits','permitted','image','spectrum','code')]
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows',
                      'balance','interior','joint_wrap_iff','passing','interrupted','both']
    def qualified(name):
        prefix = 'Short700' if name.startswith(('Pieces.','Packets.','Columns.')) else 'ShortMillion'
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
    group.add_argument('--combined',action='store_true',help='include the 331-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
