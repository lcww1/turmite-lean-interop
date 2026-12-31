"""Check 13 or 22 new flexible paths and the 307- or 311-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short700 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of each interrupted case."""
    rows = []
    for n in (62,38,26,25,30,16,18,19,350,508):
        rows += records(f'short{n}-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short700' if combined else 'Short700.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short700.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(311 if combined else 307)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):170+2*int(combined),(1,0):120,(0,1):13,(0,2):2,(1,1):2+len(wraps)} or
            len(pairs)!=17+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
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
    if (max(a for _,a,b,p in waits)!=1428 or max(b for _,a,b,p in waits)!=8418 or
            [(w,b) for w,a,b,p in waits if a==1428]!=[('LLRRLRRRLLLRRL',13)] or
            [(w,a) for w,a,b,p in waits if b==8418]!=[('LLRRRLRRRLRLLLL',1)]):
        raise ValueError('Wrong wait extremes')
    counts = (sum(p<a+b for _,a,b,p in waits),sum(p<a for _,a,b,p in waits),
              sum(p<b for _,a,b,p in waits),sum(max(a,b)<=p<a+b for _,a,b,p in waits))
    if (counts!=(37,7,16,14) or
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
    w,t,p,v = 'LRLRLRLRRRRRRLLR',645519,19680,-24-78j
    freq = Counter()
    base = {}
    z,d = 0j,1j
    for j in range(t+p):
        if t<=j:
            n = -(int(z.real)//24)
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
    if (len(freq)!=2936 or sizes!={6:231,5:129,4:456,3:379,2:842,1:899} or
            total!=6**231*5**129*4**456*3**379*2**842 or len(str(total))!=979):
        raise ValueError('Incorrect packet alphabet')
    # Rotate through each class's available symbols on six consecutive sections.
    paint = {k+(8+i)*v:opts[i%len(opts)] for k,opts in phases.items() for i in range(6)}
    sites = set(paint)
    seen = Counter()
    if len(paint)!=6*2936:
        raise ValueError('Colliding section addresses')
    blank = {}
    z,d = 0j,1j
    for j in range(t+14*p):
        if z in sites:
            seen[z] += 1
        a,b = blank.get(z,0),paint.get(z,0)
        if w[a]!=w[b]:
            raise ValueError('Changed trajectory at '+str(j))
        blank[z] = (a+1)%16
        paint[z] = (b+1)%16
        d *= 1j if w[a]=='L' else -1j
        z += d
    if any(seen[k+(8+i)*v]!=n for k,n in freq.items() for i in range(6)):
        raise ValueError('Wrong measured visit count')
    print('All per-class choices reproduce the blank walk over',j+1,'steps.')
    print('Packet alphabet sizes by class',sorted(sizes.items()))


def audit(pilot,fresh,atlas,checkout,combined):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'Short700' if combined else 'Short700.Flexible'
    modules = ['Short700.Pilot' if pilot else module]
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short700PilotExport' if pilot else 'Short700Export','short700-verified.csv',
                  13 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):6 if pilot else 12,(1,0):7 if pilot else 10}
    if pairs or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    names += ['Runs.'+s for s in ('covered','found','counted')]
    names += ['Pieces.pieces','Pieces.certify']
    names += [r['rule']+'.'+s for r in rows if int(r['period'])>=12000
              for s in ('traced','evidence')]
    examples = """
open AtlasFrontier.Short700 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LLRLRLLLRLRLRR.band.word 509077 q v :=
  fun h => (by decide : ¬ (509078 ≤ 509077)) ((LLRLRLLLRLRLRR.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLRLRLLLRLRLRR.band.word 509078 q v :=
  (LLRLRLLLRLRLRR.proved.any_rectangle _).mpr (by decide)
"""
    if not pilot:
        verify_choices()
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','recorded','clean','stable',
                  'permanent','counted','not_last','decomposition','included']
        names += ['Columns.'+s for s in ('check','split','all')]
        names += ['Packets.'+s for s in ('distinct','length','nodup','mem','Census.count',
                  'Census.present','Census.row','Census.lift','Census.legal','Census.eq',
                  'Census.image','Census.aligned','Census.spectrum')]
        names += ['Profile.'+s for s in ('digits','shape','bins','choices','freedom',
                  'representative','count','strip','ready',
                  'keys_eq','census','visits','permitted','image','spectrum','code')]
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows',
                      'balance','interior','joint_wrap_iff','passing','interrupted','both']
    check_axioms(HERE,modules,['AtlasFrontier.Short700.'+n for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial thirteen')
    group.add_argument('--combined',action='store_true',help='include the 311-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
