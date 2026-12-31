"""Check 13 or 26 new flexible paths and the 260- or 263-path census."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import re
import subprocess

import generate_short350 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate
from verify_gaps import COMMON
from verify_twelve import ARCHIVE
from hashlib import sha256
from tempfile import TemporaryDirectory
import sys


def compare(rows, checkout):
    """Check the archived source bytes before running McNamara's decider."""
    if checkout is None:
        return
    source=(checkout/ARCHIVE/'scripts/decide.py').read_bytes()
    if sha256(source).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected upstream checker')
    tests=[(r['rule'],*(int(r[k]) for k in ('period','dx','dy','clock','rectangle')))
           for r in rows]
    with TemporaryDirectory() as d:
        Path(d,'decide.py').write_bytes(source)
        run(d,sys.executable,'-I','-B','-u','-c',COMMON+f"""
for w,p,x,y,t,s in {tests!r}:
    test(w,p,(x,y),[(i,s<=i) for i in [*range(t-1,s+2),s+p]],(1,-1))
""")


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of the gap case."""
    rows = []
    for n in (62,38,26,25,30,16,18,19):
        rows += records(f'short{n}-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short350' if combined else 'Short350.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short350.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(263 if combined else 260)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):144+int(combined),(1,0):101,(0,1):12,(0,2):2,(1,1):1+len(wraps)} or
            len(pairs)!=15+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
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
    if (counts!=(34,7,15,12) or
            [z for z in waits if z[1]>z[3] and z[2]>1]!=[('LLLLLRRLRRLR',114,8,110)]):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def verify_tiled():
    """Read the trie snapshots as hex strings and compare with a flat substrate."""
    word = gen.LONG
    n,west,south,width,height = 253713,-139,-136,176,176
    directory = gen.TARGET/'Prefix'/word
    shared = (directory/'Shared.lean').read_text()
    values = {k:v[::-1].ljust(256,'0').encode()
              for k,v in re.findall(r'def (val\d+) : Nat := 0x([0-9a-f]+)',shared)}
    snapshot = re.compile(r'def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.([a-z]+),(.+)⟩')
    tiled = snapshot.findall(shared)
    for file in directory.glob('Block*.lean'):
        tiled.extend(snapshot.findall(file.read_text()))
    dense = snapshot.findall((gen.TARGET/'Terminal.lean').read_text())
    if (len(values)!=896 or sorted(int(r[0]) for r in tiled)!=[*range(1024,n,1024),n] or
            len(dense)!=360 or int(dense[0][0])!=n or int(dense[-1][0])!=307995):
        raise ValueError('Incomplete tiled prefix')
    def decode(encoded):
        if encoded.startswith('0x'):
            return encoded[2:][::-1].ljust(width*height,'0').encode()
        cells = bytearray(b'0'*(width*height))
        stream = iter(re.findall(r'\.empty|val\d+|0',encoded))
        def visit(k,stride):
            key = next(stream)
            if key=='.empty':
                return
            if key!='0':
                y,x = divmod(k,width//16)
                tile = values[key]
                for j in range(16):
                    start = (16*y+j)*width+16*x
                    cells[start:start+16] = tile[16*j:16*j+16]
            visit(k+stride,2*stride)
            visit(k+2*stride,2*stride)
        visit(0,1)
        if next(stream,None):
            raise ValueError('Trailing trie data')
        return cells
    flat = bytearray(b'0'*(width*height))
    pos,face = 0j,1j
    digits = b'0123456789abcde'
    rules = {v:(digits[(i+1)%len(word)],1j if word[i]=='L' else -1j)
             for i,v in enumerate(digits)}
    previous = 0
    for t,x,y,h,encoded in sorted(tiled,key=lambda r:int(r[0]))+dense:
        for _ in range(previous,int(t)):
            u,v = int(pos.real)-west,int(pos.imag)-south
            if not (0<=u<width and 0<=v<height):
                raise ValueError('Left the stored frame')
            i = v*width+u
            flat[i],turn = rules[flat[i]]
            face *= turn
            pos += face
        if (complex(int(x),int(y))!=pos or h!={1:'east',-1:'west',1j:'north',-1j:'south'}[face]
                or decode(encoded)!=flat):
            raise ValueError('Incorrect long state at '+t)
        previous = int(t)
    print(len(tiled),'tiled and',len(dense),'dense states match the flat replay')


def audit(pilot,fresh,atlas,checkout,combined):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'Short350' if combined else 'Short350.Flexible'
    modules = ['Short350.Pilot'] if pilot else [module]
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short350PilotExport' if pilot else 'Short350Export','short350-verified.csv',
                  13 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    expected = {(0,0):9,(1,0):4} if pilot else {(0,0):16,(1,0):9,(0,1):1}
    if pairs!=({} if pilot else {'LRRRRLRRRLLRRRLR':[407]}) or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    names += ['LLLLLRRLRRLR.'+s for s in ('clocks','edge','blockers')]
    examples = """
open AtlasFrontier.Short350 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LLLLLRRLRRLR.band.word 267331 q v :=
  fun h => (by decide : ¬ (267332 ≤ 267331)) ((LLLLLRRLRRLR.proved.any_rectangle _).mp h)
example : ∃ q v, Good LLLLLRRLRRLR.band.word 267332 q v :=
  (LLLLLRRLRRLR.proved.any_rectangle _).mpr (by decide)
"""
    if not pilot:
        sample = cumulative(rows,combined)
        verify_tiled()
        names += ['Prefix.'+gen.LONG+'.replay']+[gen.LONG+'.'+s for s in
                  ('sameState','boundary','conflicts','unequal','walk','fit','clearance','changes','steps')]
        names += ['Intervals.'+s for s in
                  ('at_index','bounds','nonempty','panel','tally','inside','translated','sound','collect')]
        names += ['Pieces.'+s for s in
                  ('merge','one','guarded','Test.least','Test.classify','certify','record')]
        names += ['roster','census','combined','longest','recorded','at407','exception','stable',
                  'permanent','counted','first_after_joint','not_last','decomposition','included']
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','long_period','mem_rows','balance','interior',
                      'joint_wrap_iff','passing','only_gap','gap_in_sample']
        examples += """
example : ∃ q v, Good LLLLLLLRRLLRLLL.band.word 253892 q v :=
  (LLLLLLLRRLLRLLL.proved.1.any_rectangle _).mpr (by decide)
example : ¬ ∃ q v, Good LRRRRLRRRLLRRRLR.band.word 320800 q v :=
  fun h => (by decide : ¬ (320801 ≤ 320800)) ((LRRRRLRRRLLRRRLR.proved.any_rectangle _).mp h)
"""
    check_axioms(HERE,modules,['AtlasFrontier.Short350.'+n for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial thirteen')
    group.add_argument('--combined',action='store_true',help='include the 263-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
