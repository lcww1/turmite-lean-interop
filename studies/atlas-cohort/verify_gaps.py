"""Reproduce the Lean results and the separate numerical gap search."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import generate_llrl
import generate_profiles
import generate_seven
from verify_frontier import HERE, SURVEY, check_axioms, run

ATLAS = 'd5b4f89c3a1a5db031ed1c7ce98b5d17b053a82dbb8d36f229969f190ffeca20'
INPUT = '7a440952cfde2b03ec1e6b245c84f007ffded49819cd1c32c3f7a5276f52a516'


def numerical(path, full):
    rows = list(csv.DictReader((HERE/'gap-scan.csv').open()))
    data = ''.join(' '.join(r[k] for k in ('rule','T','p','dx','dy'))+'\n' for r in rows)
    if sha256(data.encode()).hexdigest()!=INPUT:
        raise ValueError('Changed sample')
    if path:
        if sha256(path.read_bytes()).hexdigest()!=ATLAS:
            raise ValueError('Expected Atlas 538579e data/highways.csv')
        def stop(r):
            return int(r['full_onset'])+2*int(r['least_period'])
        fields = ['rule','full_onset','least_period','dx','dy']
        with path.open() as stream:
            records = sorted(csv.DictReader(stream),key=stop)
        if len(records)!=4880 or data!=''.join(' '.join(r[k] for k in fields)+'\n'
                for r in records if stop(r)<=100_000_000):
            raise ValueError('Incorrect Atlas selection')
    counts = Counter()
    checks, total = [], 0
    multiple = {}
    for r in rows:
        start = int(r['T'])
        gaps = int(r['gaps'])
        spans = [tuple(map(int,s.split('-'))) for s in r['failures'].split()]
        previous = start-2
        for a,b in spans:
            if not previous+1 < a <= b:
                raise ValueError(r)
            previous = b
        if gaps != sum(a>start for a,b in spans):
            raise ValueError(r)
        w = r['rule']
        if gaps>1:
            # Recover all bad cycles from the intervals, then check each rise.
            heights = [0]*int(r['p'])
            for a,b in spans:
                for i in range(a-start,b-start+1):
                    k,j = divmod(i,len(heights))
                    if heights[j]!=k:
                        raise ValueError('Non-initial failure at '+w)
                    heights[j]+=1
            adjacent = zip(heights,heights[1:]+[heights[0]-1])
            multiple[w]=[(j+1,x,y) for j,(x,y) in enumerate(adjacent) if x<y]
        primitive = w not in (w+w)[1:-1]
        counts[gaps,primitive]+=1
        if gaps:
            checks.append((r,previous))
            total += previous-start+1+int(r['p'])
    if multiple!={'LLRL':[(77,0,2)],'LLRLLLRL':[(68,0,2)],
                  'LRLLLRLRRLLLLLR':[(531,1,2),(641,1,2)],
                  'LLRLRLRLRLLRLRRL':[(272,0,4)],'LLLLRLLRRLLL':[(104,1,8)]}:
        raise ValueError(multiple)
    if counts!={(0,True):3887,(0,False):23,(1,True):11,(1,False):5,
                (2,True):2,(2,False):1,(4,True):1,(7,True):1} or total!=20915:
        raise ValueError(counts)
    with TemporaryDirectory() as directory:
        def execute(program, text):
            binary = Path(directory)/program
            run(HERE,'c++','-std=c++17','-O3','-Wall',program+'.cpp','-o',str(binary))
            return run(HERE,str(binary),input=text,stdout=subprocess.PIPE).stdout
        q = ''.join(f"{r['rule']} {r['T']} {r['p']} {r['dx']} {r['dy']} {last}\n"
                    for r,last in checks)
        if execute('gap_direct',q)!=''.join(r['rule']+','+r['failures']+'\n' for r,_ in checks):
            raise ValueError('Literal rectangle checks disagree')
        print('Direct checks passed at',total,'starts on all',len(checks),'gap-positive rows')
        if full:
            if execute('gap_scan',data)!=''.join(','.join(r.values())+'\n' for r in rows):
                raise ValueError('Numerical scan changed')
            print('Fast scan reproduced all',len(rows),'rows')
            if generate_seven.data()!=(HERE/'LastFailure/SevenData.lean').read_text():
                raise ValueError('Changed seven-gap entrance or profiles')
            print('Reproduced seven-gap entrance and period from blank numerically')


def audit():
    code = re.findall(r'def start .*?(0x[0-9a-f]+)',(HERE/'LastFailure/SevenData.lean').read_text())
    packed = re.findall(r'let packed=(0x[0-9a-f]+)n;', (HERE/'last-failure.html').read_text())
    if len(code)!=1 or code!=packed:
        raise ValueError('Seven-gap illustration uses different phases')
    if generate_llrl.replay()!=(HERE/'LastFailure/Replay.lean').read_text():
        raise ValueError('Changed checkpoints')
    if generate_profiles.data()!=(HERE/'LastFailure/Data.lean').read_text():
        raise ValueError('Changed profiles')
    run(HERE,'lake','build','LastFailure')
    names = ['contact_spec','height_spec','cycle','Correct.query','Correct.permanent',
             'Correct.last','inventory_sound','events','trace_sound','Profile.sound','sound',
             'profile_bound','LLRL.sharp','Correct.none_iff','solve_correct','checkpoints_correct','classify','LLRL.clock','LLRL.any_lag','LLRL.classified','LLRL.primitive',
             'Local.walk','Local.conflicts','Seven.recorded','Seven.exact_mask','Seven.arrival_iff',
             'Seven.evidence','Seven.schedule','Seven.starts','Seven.seven','Seven.last',
             'Gaps.unique','Gaps.length','Gaps.spec','Correct.heights','LLRL.two','LLRL.gaps',
             'Seed.heights','Seed.count','Seed.interruptions','LLRL.seg256625','Seed.unchanged','Seed.gaps','test_blank']
    for ns in ('Single','Double','Short','Long','LLRL'):
        names.extend(ns+'.'+item for item in ('schedule','exact_last'))
    tests = """
open AtlasFrontier.LastFailure
open AtlasFrontier.FinalR.LLR
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
example : lastFailed 39 18 (solve band.word 39 18 (-1,-1)) = some 55 := by decide +kernel
example : lastFailed 39 18 (fromCheckpoints window 4 at39 at57 18 (-1,-1) Single.path) =
    some 55 := by decide +kernel
example : contact ⟨0,0,2,2⟩ (3,0) (2,1) = 0 := by decide +kernel
example : contact ⟨0,0,2,2⟩ (3,0) (3,2) = 0 := by decide +kernel
example : contact ⟨0,0,2,2⟩ (0,-2) (1,-3) = 3 := by decide +kernel
example : contact ⟨0,0,2,2⟩ (1,-3) (2,-6) = 3 := by decide +kernel
example : contact ⟨0,0,2,2⟩ (1,2) (30,2) = 0 := by decide +kernel
-- Both of these interruptions begin at the wrap from residue 1 to 0.
example : Gaps.starts (threshold [⟨0,1,3⟩,⟨1,2,0⟩]) 0 2 = [2,4] := by decide +kernel
example : Gaps.count (fun _ => 1000000) 1 = 0 := by decide +kernel
example : Gaps.count (threshold Single.rows) 18 = 1 := by decide +kernel
example : Gaps.count (threshold Double.rows) 36 = 0 := by decide +kernel
example : refines 384 LLRL.rows [⟨0,384,0⟩] = false := by decide +kernel
example : refines 384 LLRL.rows [⟨0,43,1⟩] = false := by decide +kernel
example : ¬ ∃ p d, Good LLRL.band.word 256702 p d :=
  fun h => (by decide : ¬ ((256284 ≤ 256702 ∧ 256702 ≤ 256317) ∨
    (256470 ≤ 256702 ∧ 256702 ≤ 256701) ∨ 256854 ≤ 256702)) ((LLRL.any_lag _).mp h)
"""
    check_axioms(HERE,['LastFailure'],['AtlasFrontier.LastFailure.'+n for n in names],tests)
    output = run(HERE,'lake','env','lean','--run','LastFailureExport.lean',
                 stdout=subprocess.PIPE).stdout
    with SURVEY.open() as stream:
        src = next(r for r in csv.DictReader(stream) if r['rule']=='LLRL')
    if list(csv.DictReader(StringIO(output)))!=[dict(src,clock='256241')]:
        raise ValueError('LLRL survey mismatch')



def decider(checkout, tests=None):
    """Cross-check with the archived, unmodified decider on fresh inputs."""
    from verify_twelve import ARCHIVE, REV
    checker = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+ARCHIVE+'scripts/decide.py'])
    if sha256(checker).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected upstream checker')
    with TemporaryDirectory() as tmp:
        Path(tmp,'decide.py').write_bytes(checker)
        run(tmp,sys.executable,'-I','-B','-c',COMPARE if tests is None else COMMON+tests)


COMMON = """
from collections import Counter
import runpy
api = runpy.run_path('decide.py')

def advance(w,head,board,length):
    x,y,h = head
    for _ in range(length):
        k = board.get((x,y),0)
        h = (h+(1 if w[k]=='R' else -1))%4
        if k+1==len(w):
            del board[x,y]
        else:
            board[x,y] = k+1
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    return x,y,h

def test(w,p,delta,times,signs):
    old,new = {},{}
    a = (0,0,0)
    b = advance(w,a,new,p)
    prev = 0
    counts = Counter()
    for t,accepted in times:
        a = advance(w,a,old,t-prev)
        b = advance(w,b,new,t-prev)
        prev = t
        for sign in signs:
            def mapped(h,c):
                x,y,d = h
                return (sign*x,-y,sign*d%4),{(sign*i,-j):k for (i,j),k in c.items()}
            face,start = mapped(a,old)
            pose,end = mapped(b,new)
            rule = w if sign==1 else w.translate(str.maketrans('LR','RL'))
            expected = (*pose,format(api['cells_hash'](end),'016x'),len(end))
            data = dict(rule=rule,cells=start,ant=face,t=t,ref=expected)
            after,finish,_ = api['run_ant'](rule,start,face,p)
            if after!=end or finish!=pose:
                raise ValueError('Wrong endpoint at '+str(t))
            result = api['decide'](data,p,(sign*delta[0],-delta[1]))
            if not result['oracle'] or result['ok']!=accepted:
                raise ValueError(result)
            counts[rule,result.get('clause','accepted')]+=1
    print(w,len(times),counts,flush=True)

"""

COMPARE = COMMON + """
test('LLRL',384,(4,4),[(t,256284<=t<=256317 or 256470<=t<=256701 or 256854<=t)
    for t in range(256240,257238)],(1,-1))
spans = [(75970884,75971285)]+[(75971392+404*j,75971689+404*j) for j in range(7)]
sample = {75972095,75974923} | {t for a,b in spans for t in (a-1,a,b,b+1)}
test('LLLLRLLRRLLL',404,(-2,2),[(t,t>=75970884 and not any(a<=t<=b for a,b in spans))
    for t in sorted(sample)],(-1,))
"""


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the kernel in a fresh process')
    parser.add_argument('--scan',action='store_true',help='repeat the full 3,931-row C++ scan')
    parser.add_argument('--atlas',type=Path,help='check selection against the pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit()
    numerical(args.atlas,args.scan)
    if args.decider:
        decider(args.decider)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','LastFailure')
