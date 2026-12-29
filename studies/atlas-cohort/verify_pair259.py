"""Verify both blank walks, the shared onset and sharp common dimensions.

The optional checker comparison runs only the digest-pinned upstream file.
The Lean proofs are independent of these numerical checks.
"""
import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_frontier import HERE, SURVEY, check_axioms, check_entry, run
from verify_twelve import ARCHIVE, REV


@dataclass(frozen=True)
class Case:
    word: str
    p: int
    position: int
    events: int
    trace: str
    line: int
    pose_failures: int

    @property
    def sample(self):
        return self.position+3*self.p

    @property
    def mirror(self):
        return self.word.translate(str.maketrans('LR','RL'))

    @property
    def times(self):
        a,b,p = self.position,self.events,self.p
        return sorted({a-1,a,a+1,b-1,b,258,259,a+p-1,a+p,a+p+1,b+p-1,b+p,self.sample})


CASES = (
    Case('LLLLLLRRRRR',78,194,205,
         '58a2d4685703ad7d4cc3102ff3214075b37576f9bb80fe06a559006ffc7816dc',945,135),
    Case('LLLLLLRLRLR',82,190,209,
         'ccec98ddd7a57885e4e77ef94edd04aeb90b6c84a3642cb829e126f79624fcca',1161,172),
)
FACES = ('north','east','south','west')


def reconstruct(case):
    """Simulate with unreduced counts, rotating a unit vector."""
    w = case.word
    x = y = dx = 0
    dy = 1
    counts = Counter()
    states = {}
    trace = ['phase,x,y,incoming_heading,read']
    for t in range(case.sample+case.p+1):
        direction = [(0,1),(1,0),(0,-1),(-1,0)].index((dx,dy))
        phase = counts[x,y] % len(w)
        states[t] = (x,y,direction,{z:n % len(w) for z,n in counts.items() if n % len(w)})
        if case.events <= t < case.events+case.p:
            trace.append(f'{t-case.events},{x},{y},{direction},{phase}')
        if w[phase] == 'L':
            dx,dy = -dy,dx
        else:
            dx,dy = dy,-dx
        counts[x,y] += 1
        x,y = x+dx,y+dy
    if sha256(('\n'.join(trace)+'\n').encode()).hexdigest() != case.trace:
        raise ValueError('Reconstructed trace differs from the pinned Atlas trace for '+w)
    return states


def panel_tests(case,states):
    """The masked box keeps exactly the in-box northeast rays from departures."""
    for prefix,t in (('',case.events),('At259.',259),('Margin.',259),
                     (f'At{case.sample}.',case.sample)):
        visits = Counter(states[i][:2] for i in range(t,t+case.p))
        xs,ys = zip(*visits)
        pad = int(prefix == 'Margin.')
        west,south = min(xs),min(ys)
        width,height = max(xs)-west+1+pad,max(ys)-south+1+pad
        panel = [(west+i,south+j) for j in range(height) for i in range(width)]
        mask = sum(1<<i for i,(x,y) in enumerate(panel) if prefix or
                   any((x-j,y-j) in visits for j in range(min(width,height))))
        frame = f'⟨{west},{south},{width},{height}⟩'
        yield f'example : {prefix}band.frame = {frame} ∧ {prefix}band.mask = {mask:#x} := ⟨rfl,rfl⟩'
        for label,step in (('first',t),('last',t+case.p)):
            x,y,h,_ = states[step]
            code = sum((states[t][3].get(z,0)+(step != t)*visits[z]) << (8*i)
                       for i,z in enumerate(panel))
            yield f'example : {prefix}{label} = ⟨({x},{y}),.{FACES[h]},{code:#x}⟩ := by decide +kernel'


def checks(case,states):
    a,b,p = case.position,case.events,case.p
    out = ['section','open AtlasFrontier.Verified.'+case.word,
           'example : grid = (⟨-2,-2,10,10,4⟩ : TurmiteInterop.Replay.Frame) := by rfl']
    for t in case.times:
        x,y,h,cells = states[t]
        if any(not (-2 <= u < 8 and -2 <= v < 8) for u,v in cells):
            raise ValueError('Unexpected frame crossing at '+str(t))
        board = sum(c << (4*(u+2+10*(v+2))) for (u,v),c in cells.items())
        out.append(f'example : at{t} = ⟨({x},{y}),.{FACES[h]},{board:#x}⟩ := by decide +kernel')
    out.extend(panel_tests(case,states))
    # Try to erase read mismatches, move the entrance one step, alter a live
    # masked byte, cover all the omitted corners, or reverse the drift.
    out.extend([
        f'example : AtlasFrontier.Comparison.check band grid at{a+1} at{a+p+1} {a+1} {b-a-1} '
        '(fun _ => none) = false := by decide +kernel',
        f'example : window.matchesPanel 4 band first at{b-1} = false := by decide +kernel',
        f'example : window.matchesPanel 4 band {{first with code := first.code ^^^ 65536}} '
        f'at{b} = false := by decide +kernel',
        'example : ({band with mask := 0xfffffff} : TurmiteLean.Highways.Frontier.Zone).checked '
        'first last = false := by decide +kernel',
        'example : ({At259.band with drift := (-1,-1)} : TurmiteLean.Highways.Frontier.Zone).checked '
        'At259.first At259.last = false := by decide +kernel',
        'end',
    ])
    return out


def audit(walks):
    for path in [HERE/'Pair259.lean',HERE/'Pair259Export.lean',*(HERE/'Pair259').glob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Unexpected dependency in '+str(path))
    names = ['AtlasFrontier.Rectangle.'+n for n in
             'clearNE_of_snapshot enlarge through forced_corner same_displacement '
             'conflict_at_multiple corner_bound_of_cover unit_lower corner_bound'.split()]
    names.extend('AtlasFrontier.Pair.'+n for n in
                 'Gap.paired_reads Gap.poses_iff Gap.positions_iff Gap.turns_iff Gap.events_iff '
                 'minimum_box room common same_pose clear_short clear_long shared_interval '
                 'northeast shifted_northeast Both.shared shared_iff forced_extent sharp_interval '
                 'first_shared no_permanent_box'.split())
    tests = ['set_option maxRecDepth 65536','set_option maxHeartbeats 32000000']
    for case,states in zip(CASES,walks,strict=True):
        ns = 'AtlasFrontier.Verified.'+case.word+'.'
        names.extend(ns+n for n in (
            'primitive evidence cutoff match_panel entry classified result '
            'At259.entry At259.certificate Margin.entry Margin.certificate '
            f'At{case.sample}.entry At{case.sample}.certificate split_at_{case.position} '
            'events gap paired_reads positions_iff poses_iff turns_iff events_iff '
            'omitted_corner forcing_departures margin all_rectangles mcnamara returned '
            f'minimum_area_259 minimum_area_{case.sample} least_observation translates_iff '
            'repeats_iff any_rectangle rectangles_iff four_onsets').split())
        names.extend(ns+'seg'+str(t) for t in case.times)
        tests.extend(checks(case,states))
    check_axioms(HERE,['Pair259'],names,'\n'.join(tests))
    print(f'Passed {len(names)} declaration checks, {sum(len(c.times) for c in CASES)} snapshots, '
          'eight panels and ten negative tests.')


def compare(walks):
    text = run(HERE,'lake','env','lean','--run','Pair259Export.lean',stdout=subprocess.PIPE).stdout
    with SURVEY.open() as f:
        survey = list(csv.DictReader(f))
    for case,states,row in zip(CASES,walks,csv.DictReader(StringIO(text)),strict=True):
        ref, = (r for r in survey if r['rule']==case.word)
        if any(row[k]!=v for k,v in ref.items()) or row['clock']!=str(case.events):
            raise ValueError('Unexpected classification or clock for '+case.word)
        x,y,h,cells = states[case.events]
        raw = f'{x} {y} {h} -2 7 -2 7\n'.encode()+bytes(
            cells.get((i,j),0) for j in range(-2,8) for i in range(-2,8))
        checked = check_entry(row,raw)
        if checked[9:12] != (23,114,50):
            raise ValueError('Unexpected forward-ray footprint')
        print(case.word,'matched survey, pinned trace and masked entrance at',case.events,
              'with 23 rays, 114 comparisons and 50 distinct sites.')


DRIVER = """
import json,runpy,sys
api = runpy.run_path('decide.py')
def unpack(row):
    x,y,h,cells = row
    return (x,y,h),{(a,b):c for a,b,c in cells}
for word,p,t,start,finish in json.load(sys.stdin):
    ant,cells = unpack(start)
    pose,tape = unpack(finish)
    expected = (*pose,format(api['cells_hash'](tape),'016x'),len(tape))
    data = dict(rule=word,cells=cells,ant=ant,t=t,ref=expected)
    actual,face,_ = api['run_ant'](word,cells,ant,p)
    if actual != tape or face != pose:
        raise ValueError('Upstream period endpoint mismatch at '+str(t))
    print(json.dumps(api['decide'](data,p,(-1,-1))))
"""


def upstream(checkout,walks):
    def pinned(path,digest):
        raw = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+ARCHIVE+path])
        if sha256(raw).hexdigest()!=digest:
            raise ValueError('Unrecognised upstream file '+path)
        return raw
    table = pinned('results/decide_all.csv','d8eff1e3c6a121441f6a64b46062673ca2ad4fa45f395a31e9160c3c9423ccb2')
    checker = pinned('scripts/decide.py','c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7')

    for case,states in zip(CASES,walks,strict=True):
        w,p = case.mirror,case.p
        expected = f'{w},11,{p},-1,-1,{case.position},3,{case.sample},True,,28,True,'
        if table.splitlines()[case.line-1]!=expected.encode():
            raise ValueError('Unexpected McNamara witness at row '+str(case.line))

        def convert(t):
            x,y,h,tape = states[t]
            return -x,-y,(-h)%4,[(-a,-b,c) for (a,b),c in tape.items()]

        starts = [*range(259+p),case.sample]
        data = [[w,p,t,convert(t),convert(t+p)] for t in starts]
        with TemporaryDirectory(prefix='pair259-') as tmp:
            Path(tmp,'decide.py').write_bytes(checker)
            output = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                         stdout=subprocess.PIPE).stdout
        failures = Counter()
        for t,line in zip(starts,output.splitlines(),strict=True):
            answer = json.loads(line)
            if (answer['t'],answer['ok'],answer['oracle']) != (t,t >= 259,True):
                raise ValueError('Upstream comparison failed '+line)
            if t < 259:
                failures[answer['clause']] += 1
            xs,ys = zip(*[(-states[i][0],-states[i][1]) for i in range(t,t+p)])
            if answer['W'] != [min(xs),max(xs),min(ys),max(ys)]:
                raise ValueError('Unexpected departure box '+line)
            if t in (259,case.sample):
                if answer['area'] != 28:
                    raise ValueError('Unexpected area '+line)
                print('Original checker',line)
        if failures != {'a':case.pose_failures,'b':259-case.pose_failures}:
            raise ValueError('Unexpected count of original checker failures')
        print(w,'rejected 0–258, accepted 259 through',258+p,'and',case.sample)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='replay Pair259 and all imports')
    parser.add_argument('--mcnamara',type=Path,metavar='CHECKOUT',
                        help='run the pinned upstream Python checker from a local Git checkout')
    args = parser.parse_args()
    run(HERE,'lake','build','Pair259','Frontier.Export')
    walks = [reconstruct(case) for case in CASES]
    audit(walks)
    compare(walks)
    if args.mcnamara:
        upstream(args.mcnamara,walks)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Pair259')
