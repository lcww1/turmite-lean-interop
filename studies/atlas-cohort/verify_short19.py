"""Check ten or nineteen new flexible paths and the 234- or 237-path census."""
import argparse
import csv
from hashlib import sha256
import json
from io import StringIO
from pathlib import Path
import re
import subprocess

import generate_short19 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate, compare


def cumulative(new,combined):
    """Check all exported fields, including the first rectangle of the gap case."""
    rows = []
    for n in (62,38,26,25,30,16,18):
        rows += records(f'short{n}-verified.csv')
    rows += new
    wraps = records('wrap-cases-verified.csv') if combined else []
    if combined:
        rows += wraps+records('return60-verified.csv')
    name = 'rows' if combined else 'sample'
    module = 'Short19' if combined else 'Short19.Flexible'
    source = (f'import {module}\nimport Short16.Emit\n'
              f'#eval AtlasFrontier.Short16.emit AtlasFrontier.Short19.{name}\n')
    result = run(HERE,'lake','env','lean','--stdin',input=source,stdout=subprocess.PIPE)
    if (list(csv.DictReader(StringIO(result.stdout)))!=rows or
            len({r['rule'] for r in rows})!=(237 if combined else 234)):
        raise ValueError('Cumulative export mismatch')
    out,pairs = measure(rows,{r['rule'] for r in wraps})
    if (out!={(0,0):128+int(combined),(1,0):92,(0,1):11,(0,2):2,(1,1):1+len(wraps)} or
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
    if counts!=(32,6,14,12) or any(a>p and b>1 for _,a,b,p in waits):
        raise ValueError('Incorrect one-period thresholds')
    if [z for z in waits if 2*min(z[1:3])>z[3]]!=[
            ('LRLLRLRRLLLRRRL',200,305,204),('LRRLRLRLLLRRRRR',69,88,120),
            ('LLRLRLLLRLLLLLL',413,368,428)]:
        raise ValueError('Incorrect half-period thresholds')
    print('Above one period, total / first / second / neither alone',counts)


def verify_tiled():
    """Read the trie snapshots as hex strings and compare with a flat substrate."""
    word = 'LLRRLRRLRLRLR'
    n,west,south,width,height = 4146613,-112,-116,208,240
    directory = gen.TARGET/'Prefix'/word
    shared = (directory/'Shared.lean').read_text()
    values = {k:v[::-1].ljust(256,'0').encode()
              for k,v in re.findall(r'def (val\d+) : Nat := 0x([0-9a-f]+)',shared)}
    snapshot = re.compile(r'def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.([a-z]+),(.+)⟩')
    tiled = snapshot.findall(shared)
    for file in directory.glob('Block*.lean'):
        tiled.extend(snapshot.findall(file.read_text()))
    dense = snapshot.findall((gen.TARGET/(word+'.lean')).read_text())
    if (len(values)!=29497 or sorted(int(r[0]) for r in tiled)!=[*range(1024,n,1024),n] or
            len(dense)!=10 or int(dense[0][0])!=n or int(dense[-1][0])!=4146736):
        raise ValueError('Incomplete rigid prefix')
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
    digits = b'0123456789abc'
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
            raise ValueError('Incorrect rigid state at '+t)
        previous = int(t)
    print(len(tiled),'tiled and',len(dense),'dense states match the flat replay')


def packets(rows):
    """Paint all 36 packets once. Compare turns on the whole path to x >= 118."""
    from collections import Counter
    from itertools import product
    word = 'LLLLLLLLLLLRL'
    row, = (r for r in rows if r['rule']==word)
    t,p = int(row['clock']),int(row['period'])
    if (t,p,int(row['dx']),int(row['dy']),int(row['min_visits']))!=(245516,676,2,-2,10):
        raise ValueError('Wrong translating strip')
    counts = [10,21,33,45,51,52,37,28,27,23,11]
    lower,upper = (0,1,12),(0,12)
    for i,n in enumerate(counts):
        allowed = tuple(a for a in range(len(word)) if all(
            word[(a+j)%len(word)]==word[j%len(word)] for j in range(n)))
        expected = lower if i==0 else upper if i==10 else (0,)
        if allowed!=expected:
            raise ValueError('Wrong boundary choices')
    blank,paint = {},{}
    def site(x,d):
        return complex(x,d-x)
    for i,(a,b,c,d) in enumerate(product(lower,lower,upper,upper)):
        x = 46+2*i
        paint.update({site(x,-28):a,site(x+1,-28):b,site(x,-18):c,site(x+1,-18):d})
    visits,block = Counter(),Counter()
    z,direction = 0j,1j
    for step in range(t+50*p):
        a,b = blank.get(z,0),paint.get(z,0)
        if word[a]!=word[b]:
            raise ValueError('Different turn on painted tape at '+str(step))
        if 46<=z.real<118:
            visits[z] += 1
        if t<=step<t+p:
            block[z.real+z.imag,z.real%2] += 1
        blank[z],paint[z] = (a+1)%len(word),(b+1)%len(word)
        direction *= 1j if word[a]=='L' else -1j
        z += direction
    if (block!={(i-28,r):n for i,n in enumerate(counts) for r in range(2)} or
            visits!={site(x,i-28):n for i,n in enumerate(counts) for x in range(46,118)}):
        raise ValueError('Different diagonal counts')
    print('36 packets,',len(visits),'visited sites and',sum(visits.values()),'departures checked')


def compare_golly(directory):
    """Decode the certified finite frames and compare complete bridge states."""
    word = 'LRLLRRL'
    source = (gen.TARGET/(word+'.lean')).read_text()
    grid = re.search(r'def grid : Frame := ⟨([-0-9,]+)⟩',source)
    west,south,width,height,bits = map(int,grid[1].split(','))
    shots = re.findall(r'def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.([a-z]+),0x([a-f0-9]+)⟩',
                       source)
    steps = [int(s[0]) for s in shots]
    if (len(steps)!=198 or len(steps)!=source.count('def at') or
            steps!=sorted(set(steps)) or steps[-1]!=192800):
        raise ValueError('Incomplete LRLLRRL checkpoint list')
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
    check_gaps(directory,word)
    print(len(steps),'LRLLRRL states match. Final SHA-256',sha256(actual).hexdigest())


def check_gaps(directory,word):
    """Use whole Golly states on either side of the lag at each interrupted start."""
    from generate_profiles import run, hull
    t, q = 192632, 840
    starts = [*range(176,234),*range(350,396)]
    path,initial,_,_,_ = run(word,t,396+q)
    def phases(offset):
        board = {z:c for z,c in initial.items() if c}
        previous = 0
        for i in starts:
            u = i+offset
            for z in path[previous:u]:
                c = (board.get(z,0)+1)%len(word)
                if c:
                    board[z] = c
                else:
                    del board[z]
            previous = u
            data = json.loads((directory/f'run-{t+u}'/'state.json').read_text())
            x,y = path[u]
            a,b = path[u-1]
            face = [(0,1),(1,0),(0,-1),(-1,0)].index((x-a,y-b))
            actual = {(a,b):v for a,b,v in data['cells']}
            if (data['format']!='turmite-golly-state-v1' or data['rule']!=word or
                    data['step']!=t+u or data['head']!=[x,y,face,1] or
                    len(actual)!=len(data['cells']) or actual!=board):
                raise ValueError('Different Golly state at '+str(t+u))
            yield actual
    intervals = [(177,233,46,-26,1),(177,227,45,-26,1),
                 (183,233,46,-27,2),(183,227,45,-27,4),(351,395,47,-29,1)]
    pairs = 0
    for i,a,b in zip(starts,phases(0),phases(q),strict=True):
        x0,y0,width,height = hull(path[i:i+q])
        shifted = {(x-10,y+10):v for (x,y),v in b.items()}
        found = set()
        for x,y in a.keys()|shifted.keys():
            old,new = a.get((x,y),0),shifted.get((x,y),0)
            if old==new:
                continue
            # The copy shifts by (10,-10). Include every copy containing (x,y).
            for k in range((x-x0)//10+1):
                if x-10*k<x0+width and y0<=y+10*k<y0+height:
                    found.add((k,x,y,old,new))
        if found!={(0,x,y,v,0) for lo,stop,x,y,v in intervals if lo<=i<stop}:
            raise ValueError('Different physical discrepancies at '+str(t+i))
        pairs += len(found)
    if pairs!=244:
        raise ValueError('Wrong number of interrupted comparisons')
    print('208 Golly states cover 100 failures, four passing neighbours and 244 unequal pairs')


def audit(pilot,fresh,atlas,checkout,combined,golly=None):
    for file,source in gen.files(pilot):
        if file.read_text()!=source:
            raise ValueError('Regeneration differs at '+str(file))
    module = 'Short19' if combined else 'Short19.Flexible'
    modules = ['Short19.Pilot'] if pilot else [module,'Short19.Rigid','Short19.Choices']
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short19PilotExport' if pilot else 'Short19Export','short19-verified.csv',
                  10 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    out,pairs = measure(rows)
    if pairs or out!=({(0,0):7,(1,0):3} if pilot else {(0,0):11,(1,0):8}):
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    examples = """
open AtlasFrontier.Short19 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LRLLRRL.band.word 192731 q v :=
  fun h => (by decide : ¬ (192732 ≤ 192731)) ((LRLLRRL.proved.any_rectangle _).mp h)
example : ∃ q v, Good LRLLRRL.band.word 192732 q v :=
  (LRLLRRL.proved.any_rectangle _).mpr (by decide)
"""
    if not pilot:
        sample = cumulative(rows,combined)
        packets(rows)
        verify_tiled()
        names += ['ranks','fits_turns','mem_phases','fits_count','Prefix.'+gen.WORD+'.replay',gen.WORD+'.sameState']
        names += ['Choices.'+name for name in
                  ('tail','clear','profile','reached','frequency','exact_phase','fixed_path','size',
                   'constrained','allowed_packet','recover','realize','stored','periods','spectrum',
                   'displacement','painted_spectrum','alternating')]
        names += ['roster','census','combined','longest','recorded','regular','stable','permanent',
                  'counted','decomposition','included']
        if combined:
            stages(sample)
            names += ['extended','extrema','stages','both_long','visits','mem_rows','balance','interior',
                      'joint_wrap_iff','passing','only_gap','gap_in_sample']
        rigid = export('Rigid19Export','rigid19-verified.csv')
        validate(rigid,atlas=atlas,roster=[gen.rigid_input()])
        names += [rigid[0]['rule']+'.'+s for s in ('proved','rigid','no_alternative','clocks')]
        rows += rigid
        examples += """
example : phases Choices.w 10 0 = [0,1,12] := by decide +kernel
example : phases Choices.w 11 0 = [0,12] := by decide +kernel
example : phases Choices.w 10 2 = [2] := by decide +kernel
example : TurmiteInterop.Itinerary.Fits Choices.w TurmiteInterop.blank (46,-74) 12 :=
  (Choices.exact_phase _ (by decide) _).mpr ⟨by decide,fun _ => by decide⟩
example : ¬ TurmiteInterop.Itinerary.Fits Choices.w TurmiteInterop.blank (46,-73) 12 :=
  fun h => (by decide : ¬ Choices.permits (Choices.diagonal (46,-73)) 12)
    (((Choices.exact_phase _ (by decide) _).mp h).2 (by decide))
example : ∃ q v, Good LLLLLLLLLLLRL.band.word 245516 q v :=
  (LLLLLLLLLLLRL.proved.any_rectangle _).mpr (by decide)
example : ¬ ∃ q v, Good LLRRLRRLRLRLR.band.word 4146619 q v :=
  fun h => (by decide : ¬ (4146620 ≤ 4146619)) ((LLRRLRRLRLRLR.clocks _).2.2.2.2.mp h)
"""
    check_axioms(HERE,modules,['AtlasFrontier.Short19.'+n for n in names],examples)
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
    group.add_argument('--pilot',action='store_true',help='only the initial ten')
    group.add_argument('--combined',action='store_true',help='include the 237-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    parser.add_argument('--golly',type=Path,help='LRLLRRL bridge states under run-<step>/state.json')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined,args.golly)
