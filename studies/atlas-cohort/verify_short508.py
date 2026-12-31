"""Check 15 or 25 new flexible paths and the 285- or 289-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
from collections import Counter
import subprocess

import generate_short508 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of each interrupted case."""
    rows = []
    for n in (62,38,26,25,30,16,18,19,350):
        rows += records(f'short{n}-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')+records('gap328-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short508' if combined else 'Short508.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short508.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(289 if combined else 285)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):158+2*int(combined),(1,0):110,(0,1):13,(0,2):2,(1,1):2+len(wraps)} or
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
    if (counts!=(36,7,15,14) or
            [z for z in waits if z[1]>z[3] and z[2]>1]!=[('LLLLLRRLRRLR',114,8,110)]):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428),('LRLRRLRRRLRRR',223,121,234),
            ('LLLRLLRLLRRLRRRR',173,140,176)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def verify_choices():
    """Paint each packet once on successive sections and replay both tapes."""
    w = 'LLLLLRLLLLRLLLLL'
    n,p,v = 398006,2320,6-6j
    keys = (complex(0,-50),complex(0,-28),complex(2,-30),complex(4,-32))
    symbols = (0,11,12,13,14,15)
    blank,paint = {},{}
    packets = set()
    for i in range(1296):
        packet = tuple(symbols[i//(6**k)%6] for k in range(4))
        packets.add(packet)
        for z,a in zip(keys,packet):
            paint[z+(9+i)*v] = a
    if len(packets)!=1296:
        raise ValueError('Repeated packet')
    z,d = 0j,1j
    counts = Counter()
    for t in range(n+p*(1296+9)):
        if n<=t<n+p:
            counts[z-(int(z.real)//6)*v] += 1
        a,b = blank.get(z,0),paint.get(z,0)
        if w[a]!=w[b]:
            raise ValueError(f'First disagreement at {t}')
        blank[z],paint[z] = (a+1)%len(w),(b+1)%len(w)
        d *= 1j if w[a]=='L' else -1j
        z += d
    region = {complex(x,y) for x in range(6) for y in range(-50,-27)
              if x+y < -28 or (x+y == -28 and x%2 == 0)}
    if (set(counts)!=region or len(counts)!=120 or
            {z for z,k in counts.items() if k<6}!=set(keys)):
        raise ValueError('Incorrect visited section')
    for z,k in counts.items():
        phases = tuple(i for i in range(16) if all(w[j%16]==w[(i+j)%16] for j in range(k)))
        if phases != (symbols if z in keys else (0,)) or (z in keys and k!=5):
            raise ValueError('Incorrect phase count')
    print('All 1296 packets in sequence match the blank path for',t+1,'moves')


def verify_delay():
    """Compute disagreements directly on the two tapes at observation onset."""
    w,t,p,v = 'LLRRLRRRLLLRRL',354711,6112,-24j
    z,d = 0j,1j
    tape,path = {},[]
    for i in range(t+p):
        if i==t:
            base = tape.copy()
        if i>=t:
            path.append(z)
        a = tape.get(z,0)
        tape[z] = (a+1)%len(w)
        d *= 1j if w[a]=='L' else -1j
        z += d
    conflicts = {u for u in base.keys()|{z-v for z in tape} if base.get(u,0)!=tape.get(u+v,0)}
    path.extend(z+v for z in path[:13])
    for j in range(14):
        window = path[j:j+p]
        left,right = min(z.real for z in window),max(z.real for z in window)
        low,high = min(z.imag for z in window),max(z.imag for z in window)
        if (left,right,low,high)!=(-2,19,-114,-62-int(j>=7)-int(j>=13)):
            raise ValueError('Unexpected hull')
        # The height exceeds |dy|, hence the sweep fills this whole half-strip.
        bad = {z for z in conflicts if left<=z.real<=right and z.imag<=high}
        expected = {complex(x,y) for x in [4,5,6,15,16,17,18,19] for y in [-63,-62] if y<=high}
        if bad!=expected:
            raise ValueError('Unexpected blockers')
    print('The two eight-site rows leave at offsets 7 and 13')


def audit(pilot,fresh,atlas,checkout,combined):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'Short508' if combined else 'Short508.Flexible'
    modules = ['Short508.Pilot' if pilot else module]
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short508PilotExport' if pilot else 'Short508Export','short508-verified.csv',
                  15 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):8 if pilot else 14,(1,0):5 if pilot else 9,(0,1):1,(1,1):1}
    if pairs!={'LRRRLRLRLLLLLR':[101],'LLRRRLRRLRRRL':[126]} or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    verify_choices()
    verify_delay()
    names += ['LLRRLRRRLLLRRL.'+s for s in ('clocks','edge','inventory','blockers')]
    names += ['Sections.'+s for s in ('rebuild','escapes','exists_ready','Ready.reached','Ready.address',
                                     'Ready.phases','Ready.written','Ready.decorate_iff',
                                     'Ready.fits','Ready.frequency','Ready.compare','Ready.period',
                                     'Ready.aligned')]
    names += ['Alphabet.'+s for s in ('valid','read_write','write_read','packet_number',
                                     'number_packet','count')]
    names += ['Choices.'+s for s in ('ready','keys_eq','five','occurs','six','visits','exact_phase',
                                    'shape','size','key_iff','strip_iff','visited','boundary','options',
                                    'recover','realize','stored','packet_eq','periods','aligned','tails',
                                    'spectrum','painted_spectrum','code')]
    examples = """
open AtlasFrontier.Short508 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LLRRLRRRLLLRRL.band.word 354723 q v :=
  fun h => (by decide : ¬ (354724 ≤ 354723)) ((LLRRLRRRLLLRRL.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLRRLRRRLLLRRL.band.word 354724 q v :=
  (LLRRLRRRLLLRRL.proved.any_rectangle _).mpr (by decide)
example : ∃ t, Choices.X t = (54,-104) :=
  (Choices.visited _ (by decide)).mpr (by unfold Choices.region;decide)
example : ¬ ∃ t, Choices.X t = (55,-105) :=
  fun h => (by unfold Choices.region;decide : ¬ Choices.region (55,-105))
    ((Choices.visited _ (by decide)).mp h)
"""
    if not pilot:
        sample = cumulative(rows,combined)
        names += ['roster','census','combined','longest','recorded','at101','at126','exceptions',
                  'one_pair','stable','permanent','counted','after_pass','not_last','decomposition',
                  'included']
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows',
                      'balance','interior','joint_wrap_iff','passing','interrupted','both']
    check_axioms(HERE,modules,['AtlasFrontier.Short508.'+n for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial fifteen')
    group.add_argument('--combined',action='store_true',help='include the 289-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
