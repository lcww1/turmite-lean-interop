"""Verify the short blank classification and the three onset thresholds.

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

WORD = 'LLLLLLLLRRR'
NAMESPACE = 'AtlasFrontier.Verified.' + WORD
TIMES = (177,178,179,180,182,185,333,334,335,491,646)
TRACE = 'c694b2954bab4332cafa8b66264663aabfee207223c6d78dd2c77f380f1310b3'
REV = 'a9dfa4db41fd804621538207b652c955bd8db982'
ARCHIVE = 'experiments/archive/2026-10-highway-decider/'


def reconstruct():
    """Walk in east/north coordinates with an unreduced visit count."""
    x = y = dx = 0
    dy = 1
    counts = Counter()
    states = {}
    trace = ['phase,x,y,incoming_heading,read']
    for t in range(803):
        direction = [(0,1),(1,0),(0,-1),(-1,0)].index((dx,dy))
        phase = counts[x,y] % len(WORD)
        if t in TIMES or t in (336,802):
            states[t] = (x,y,direction,{z:n % len(WORD) for z,n in counts.items() if n % len(WORD)})
        if 179 <= t < 335:
            trace.append(f'{t-179},{x},{y},{direction},{phase}')
        if WORD[phase] == 'L':
            dx,dy = -dy,dx
        else:
            dx,dy = dy,-dx
        counts[x,y] += 1
        x,y = x+dx,y+dy
    if sha256(('\n'.join(trace)+'\n').encode()).hexdigest() != TRACE:
        raise ValueError('Reconstructed trace differs from pinned Atlas trace')
    return states


def audit(states):
    for path in [HERE/'Eleven.lean',HERE/'ElevenExport.lean',*(HERE/'Eleven').glob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Unexpected dependency in '+str(path))
    names = ['AtlasFrontier.'+n for n in
             'Rectangle.propagate_all Rectangle.readings Rectangle.of_checked '
             'Mirror.advance Mirror.blank Mirror.rectangle'.split()]
    names.extend(NAMESPACE+'.'+n for n in
                 'primitive evidence cutoff match_panel entry classified result '
                 'At180.entry At180.certificate At646.entry At646.certificate '
                 'split_at_178 events positions_iff poses_iff events_iff omitted_corner '
                 'no_rectangle_179 first_rectangle mcnamara returned mcnamara_events '
                 'least_observation translates_iff repeats_iff minimum_area_180 minimum_area_646'.split())
    tests = ['open '+NAMESPACE,'set_option maxRecDepth 65536','set_option maxHeartbeats 32000000',
             'example : grid = (⟨-2,-2,14,14,4⟩ : TurmiteInterop.Replay.Frame) := by rfl']
    for t in TIMES:
        names.append(NAMESPACE+'.seg'+str(t))
        x,y,h,cells = states[t]
        if any(not (-2 <= a < 12 and -2 <= b < 12) for a,b in cells):
            raise ValueError('Unexpected frame crossing')
        board = sum(c << (4*(a+2+14*(b+2))) for (a,b),c in cells.items())
        face = ('north','east','south','west')[h]
        tests.append(f'example : at{t} = ⟨({x},{y}),.{face},{board:#x}⟩ := by decide +kernel')
    tests.extend([
        'example : window.matchesPanel 4 band first at178 = false := by decide +kernel',
        'example : window.matchesPanel 4 band {first with code := first.code ^^^ 256} at179 = false := by decide +kernel',
        'example : ({band with mask := 0x7ffffffff} : TurmiteLean.Highways.Frontier.Zone).checked first last = false := by decide +kernel',
        'example : ({At646.band with drift := (-2,-2)} : TurmiteLean.Highways.Frontier.Zone).checked At646.first At646.last = false := by decide +kernel',
    ])
    check_axioms(HERE,['Eleven'],names,'\n'.join(tests))
    print(f'Passed {len(names)} named axiom checks, 11 snapshots and four negative tests.')


def compare(states):
    text = run(HERE,'lake','env','lean','--run','ElevenExport.lean',stdout=subprocess.PIPE).stdout
    row, = csv.DictReader(StringIO(text))
    with SURVEY.open() as f:
        ref, = (r for r in csv.DictReader(f) if r['rule']==WORD)
    if any(row[k]!=v for k,v in ref.items()) or row['clock']!='179':
        raise ValueError('Unexpected classification or clock')
    x,y,h,cells = states[179]
    # Include explicit zero padding out to the entire shared write frame.
    raw = f'{x} {y} {h} -2 11 -2 11\n'.encode()+bytes(
        cells.get((i,j),0) for j in range(-2,12) for i in range(-2,12))
    checked = check_entry(row,raw)
    if checked[9]!=34:
        raise ValueError('Expected all but one cell of the 35-cell rectangle')
    print('Matched survey, pinned 156-step trace and 179 entrance with',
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
    data = dict(rule='RRRRRRRRLLL',cells=cells,ant=ant,t=t,ref=expected)
    actual,face,_ = api['run_ant'](data['rule'],cells,ant,156)
    if actual != tape or face != pose:
        raise ValueError('Upstream period endpoint mismatch at '+str(t))
    print(json.dumps(api['decide'](data,156,(-2,-2))))
"""


def upstream(checkout, states):
    def pinned(path,digest):
        raw = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+ARCHIVE+path])
        if sha256(raw).hexdigest()!=digest:
            raise ValueError('Unrecognised upstream file '+path)
        return raw
    table = pinned('results/decide_all.csv','d8eff1e3c6a121441f6a64b46062673ca2ad4fa45f395a31e9160c3c9423ccb2')
    if table.splitlines()[986]!=b'RRRRRRRRLLL,11,156,-2,-2,178,3,646,True,,35,True,':
        raise ValueError('Unexpected McNamara witness')
    checker = pinned('scripts/decide.py','c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7')

    def convert(t):
        x,y,h,tape = states[t]
        return -x,-y,(-h)%4,[(-a,-b,c) for (a,b),c in tape.items()]

    expected = {178:('a',35),179:('b',35),180:(None,30),646:(None,35)}
    data = [[t,convert(t),convert(t+156)] for t in expected]
    with TemporaryDirectory(prefix='eleven-') as tmp:
        Path(tmp,'decide.py').write_bytes(checker)
        output = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                     stdout=subprocess.PIPE).stdout
    for (t,(clause,area)),line in zip(expected.items(),output.splitlines(),strict=True):
        answer = json.loads(line)
        if (answer['t'],answer['ok'],answer['oracle'],answer.get('clause'),answer['area']) != (
                t,clause is None,True,clause,area):
            raise ValueError('Upstream comparison failed '+line)
        print('Original checker',line)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='replay Eleven and all imports')
    parser.add_argument('--mcnamara',type=Path,metavar='CHECKOUT',
                        help='run the pinned upstream Python checker from a local Git checkout')
    args = parser.parse_args()
    run(HERE,'lake','build','Eleven','Frontier.Export')
    reconstructed = reconstruct()
    audit(reconstructed)
    compare(reconstructed)
    if args.mcnamara:
        upstream(args.mcnamara,reconstructed)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Eleven')
