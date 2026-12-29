"""Verify the short blank classification and the four onset thresholds.

The optional upstream comparison runs only a pinned copy of McNamara's
checker in a separate Python process. It supplies no premise to Lean.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_frontier import HERE, SURVEY, check_axioms, check_entry, run

WORD = 'LLLLLRRLLRLL'
NAMESPACE = 'AtlasFrontier.Verified.' + WORD
TIMES = (161,162,163,186,187,222,223,235,236,237,254,260,261,384)
TRACE = '8b8eb060d075002fdb6d79922b0091e07d1e5fd0f606c730ed82604a4494b8cf'
REV = 'a9dfa4db41fd804621538207b652c955bd8db982'
ARCHIVE = 'experiments/archive/2026-10-highway-decider/'


def reconstruct():
    """Walk in east/north coordinates with an unreduced visit count."""
    x = y = dx = 0
    dy = 1
    counts = Counter()
    states = {}
    trace = ['phase,x,y,incoming_heading,read']
    for t in range(459):
        direction = [(0,1),(1,0),(0,-1),(-1,0)].index((dx,dy))
        phase = counts[x,y] % len(WORD)
        states[t] = (x,y,direction,{z:n % len(WORD) for z,n in counts.items() if n % len(WORD)})
        if 187 <= t < 261:
            trace.append(f'{t-187},{x},{y},{direction},{phase}')
        if WORD[phase] == 'L':
            dx,dy = -dy,dx
        else:
            dx,dy = dy,-dx
        counts[x,y] += 1
        x,y = x+dx,y+dy
    if sha256(('\n'.join(trace)+'\n').encode()).hexdigest() != TRACE:
        raise ValueError('Reconstructed trace differs from pinned Atlas trace')
    return states


def panel_tests(states):
    """Derive the packed panel endpoints independently of the Lean replays."""
    for prefix,t in (('',187),('At223.',223),('Margin.',223),('At384.',384)):
        visits = Counter(states[i][:2] for i in range(t,t+74))
        xs,ys = zip(*visits)
        pad = int(prefix == 'Margin.')
        west,south = min(xs),min(ys)
        width,height = max(xs)-west+1+pad,max(ys)-south+1+pad
        panel = [(west+i,south+j) for j in range(height) for i in range(width)]
        mask = (1 << len(panel))-1-int(t == 187)
        frame = f'⟨{west},{south},{width},{height}⟩'
        yield f'example : {prefix}band.frame = {frame} ∧ {prefix}band.mask = {mask:#x} := ⟨rfl,rfl⟩'
        for label,step in (('first',t),('last',t+74)):
            x,y,h,_ = states[step]
            face = ('north','east','south','west')[h]
            # The final bytes store the entrance phase plus all writes, before reduction.
            code = sum((states[t][3].get(z,0)+(step != t)*visits[z]) << (8*i)
                       for i,z in enumerate(panel))
            yield f'example : {prefix}{label} = ⟨({x},{y}),.{face},{code:#x}⟩ := by decide +kernel'


def audit(states):
    for path in [HERE/'Twelve.lean',HERE/'TwelveExport.lean',*(HERE/'Twelve').glob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Unexpected dependency in '+str(path))
    names = ['AtlasFrontier.'+n for n in
             'Rectangle.propagate_all Rectangle.readings Rectangle.of_checked '
             'Mirror.advance Mirror.blank Mirror.rectangle Comparison.state_at Comparison.sound '
             'Rectangle.advance Rectangle.delay Rectangle.all_later '
             'readings_of_entrance conflict_persists Rectangle.excludes_conflict Rectangle.contains_time'.split()]
    names.extend(NAMESPACE+'.'+n for n in
                 'primitive evidence cutoff match_panel entry classified result '
                 'At223.entry At223.certificate At384.entry At384.certificate '
                 'Margin.entry Margin.certificate all_rectangles rectangles_iff '
                 'split_at_162 bridge paired_reads events positions_iff poses_iff events_iff omitted_corner '
                 'no_rectangle first_rectangle four_onsets mcnamara returned mcnamara_events '
                 'least_observation translates_iff repeats_iff minimum_area_223 minimum_area_384'.split())
    tests = ['open '+NAMESPACE,'set_option maxRecDepth 65536','set_option maxHeartbeats 32000000',
             'example : grid = (⟨-2,-2,10,10,4⟩ : TurmiteInterop.Replay.Frame) := by rfl']
    for t in TIMES:
        names.append(NAMESPACE+'.seg'+str(t))
        x,y,h,cells = states[t]
        if any(not (-2 <= a < 8 and -2 <= b < 8) for a,b in cells):
            raise ValueError('Unexpected frame crossing')
        board = sum(c << (4*(a+2+10*(b+2))) for (a,b),c in cells.items())
        face = ('north','east','south','west')[h]
        tests.append(f'example : at{t} = ⟨({x},{y}),.{face},{board:#x}⟩ := by decide +kernel')
    tests.extend(panel_tests(states))
    tests.extend([
        'example : AtlasFrontier.Comparison.check band grid at163 at237 163 24 (fun _ => none) = false := by decide +kernel',
        'example : window.matchesPanel 4 band first at186 = false := by decide +kernel',
        'example : window.matchesPanel 4 band {first with code := first.code ^^^ 256} at187 = false := by decide +kernel',
        'example : ({band with mask := 0xffffff} : TurmiteLean.Highways.Frontier.Zone).checked first last = false := by decide +kernel',
        'example : ({At384.band with drift := (-1,-1)} : TurmiteLean.Highways.Frontier.Zone).checked At384.first At384.last = false := by decide +kernel',
    ])
    check_axioms(HERE,['Twelve'],names,'\n'.join(tests))
    print(f'Passed {len(names)} named axiom checks, {len(TIMES)} snapshots, four panels and five negative tests.')


def compare(states):
    text = run(HERE,'lake','env','lean','--run','TwelveExport.lean',stdout=subprocess.PIPE).stdout
    row, = csv.DictReader(StringIO(text))
    with SURVEY.open() as f:
        ref, = (r for r in csv.DictReader(f) if r['rule']==WORD)
    if any(row[k]!=v for k,v in ref.items()) or row['clock']!='187':
        raise ValueError('Unexpected classification or clock')
    x,y,h,cells = states[187]
    # Include explicit zero padding out to the entire shared write frame.
    raw = f'{x} {y} {h} -2 7 -2 7\n'.encode()+bytes(
        cells.get((i,j),0) for j in range(-2,8) for i in range(-2,8))
    checked = check_entry(row,raw)
    if checked[9:12] != (23,115,50):
        raise ValueError('Unexpected forward-ray footprint')
    print('Matched survey, pinned 74-step trace and 187 entrance with',
          checked[9],'rays,',checked[10],'comparisons and',checked[11],'distinct sites.')


# Load only the hashed upstream script. The expected state comes from the
# independent count walk, including nonzero cells outside the candidate box.
DRIVER = """
import json,runpy,sys
api = runpy.run_path('decide.py')
def unpack(row):
    x,y,h,cells = row
    return (x,y,h),{(a,b):c for a,b,c in cells}
for t,start,finish in json.load(sys.stdin):
    ant,cells = unpack(start)
    pose,tape = unpack(finish)
    expected = (*pose,format(api['cells_hash'](tape),'016x'),len(tape))
    data = dict(rule='RRRRRLLRRLRR',cells=cells,ant=ant,t=t,ref=expected)
    actual,face,_ = api['run_ant'](data['rule'],cells,ant,74)
    if actual != tape or face != pose:
        raise ValueError('Upstream period endpoint mismatch at '+str(t))
    print(json.dumps(api['decide'](data,74,(-1,-1))))
"""


def upstream(checkout, states):
    def pinned(path,digest):
        raw = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+ARCHIVE+path])
        if sha256(raw).hexdigest()!=digest:
            raise ValueError('Unrecognised upstream file '+path)
        return raw
    table = pinned('results/decide_all.csv','d8eff1e3c6a121441f6a64b46062673ca2ad4fa45f395a31e9160c3c9423ccb2')
    if table.splitlines()[3086]!=b'RRRRRLLRRLRR,12,74,-1,-1,162,3,384,True,,28,True,':
        raise ValueError('Unexpected McNamara witness')
    checker = pinned('scripts/decide.py','c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7')

    def convert(t):
        x,y,h,tape = states[t]
        return -x,-y,(-h)%4,[(-a,-b,c) for (a,b),c in tape.items()]

    starts = [*range(297),384]
    data = [[t,convert(t),convert(t+74)] for t in starts]
    with TemporaryDirectory(prefix='twelve-') as tmp:
        Path(tmp,'decide.py').write_bytes(checker)
        output = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                     stdout=subprocess.PIPE).stdout
    failures = Counter()
    for t,line in zip(starts,output.splitlines(),strict=True):
        answer = json.loads(line)
        if (answer['t'],answer['ok'],answer['oracle']) != (t,t >= 223,True):
            raise ValueError('Upstream comparison failed '+line)
        if t < 223:
            failures[answer['clause']] += 1
        xs,ys = zip(*[(-states[i][0],-states[i][1]) for i in range(t,t+74)])
        if answer['W'] != [min(xs),max(xs),min(ys),max(ys)]:
            raise ValueError('Unexpected departure box '+line)
        if t in (223,384):
            if answer['area'] != 28:
                raise ValueError('Unexpected area '+line)
            print('Original checker',line)
    if failures != {'a':124,'b':99}:
        raise ValueError('Unexpected count of original checker failures')
    print('Original checker rejected 0–222 (124 pose, 99 overlap), accepted 223–296 and 384.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='replay Twelve and all imports')
    parser.add_argument('--mcnamara',type=Path,metavar='CHECKOUT',
                        help='run the pinned upstream Python checker from a local Git checkout')
    args = parser.parse_args()
    run(HERE,'lake','build','Twelve','Frontier.Export')
    reconstructed = reconstruct()
    audit(reconstructed)
    compare(reconstructed)
    if args.mcnamara:
        upstream(args.mcnamara,reconstructed)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Twelve')
