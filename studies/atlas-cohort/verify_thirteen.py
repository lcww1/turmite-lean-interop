"""Check the 13-letter walk and its reflected board escape from blank."""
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
from verify_pair259 import FACES, reconstruct
from verify_twelve import ARCHIVE, REV


class Walk:
    # The shared trace reconstructor runs through sample + p.
    word = 'LLLLLLRRRRLRL'
    mirror = 'RRRRRRLLLLRLR'
    p = 180
    events = 233
    sample = 471
    trace = '29a90a6e52ded231687b59156f3df026c42936e55f1f319e9fb8d85bcefbfbe5'
    times = (209,210,211,232,233,290,291,302,323,389,390,391,412,413)


def panel_tests(states):
    for prefix,t,pad in (('',233,0),('At291.',291,0),('Margin.',291,2)):
        visits = Counter(states[i][:2] for i in range(t,t+180))
        xs,ys = zip(*visits)
        west,south = min(xs),min(ys)
        width,height = max(xs)-west+1+pad,max(ys)-south+1+pad
        panel = [(west+i,south+j) for j in range(height) for i in range(width)]
        # Keep *both* residue constraints on each (2,2) ray.
        mask = sum(1<<i for i,(x,y) in enumerate(panel) if prefix or
                   any((x-2*j,y-2*j) in visits for j in range(min(width,height))))
        frame = f'⟨{west},{south},{width},{height}⟩'
        yield f'example : {prefix}band.frame = {frame} ∧ {prefix}band.mask = {mask:#x} := ⟨rfl,rfl⟩'
        for label,step in (('first',t),('last',t+180)):
            x,y,h,_ = states[step]
            code = sum((states[t][3].get(z,0)+(step != t)*visits[z]) << (8*i)
                       for i,z in enumerate(panel))
            yield f'example : {prefix}{label} = ⟨({x},{y}),.{FACES[h]},{code:#x}⟩ := by decide +kernel'


def audit(states):
    for path in [HERE/'ThirteenExport.lean',*(HERE/'Thirteen'/f'{name}.lean'
                                               for name in ('Walk','Case','Exit'))]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Unexpected dependency in '+str(path))
    ns = 'AtlasFrontier.Verified.'+Walk.word
    names = [ns+'.'+n for n in (
        'primitive evidence cutoff match_panel entry classified result '
        'At291.entry At291.certificate Margin.entry Margin.certificate split_at_210 '
        'events gap paired_reads positions_iff poses_iff turns_iff events_iff '
        'omitted_corner forcing_departures margin half_lag three_conflicts '
        'least_observation translates_iff repeats_iff Exit.census Exit.dimensions '
        'Exit.archived Exit.archived_dimensions Exit.mirrored').split()]
    names.extend(ns+'.seg'+str(t) for t in Walk.times)
    names.extend('AtlasFrontier.Translation.Gap.'+n for n in
                 'paired_reads positions_iff poses_iff turns_iff events_iff'.split())
    tests = ['set_option maxRecDepth 65536','set_option maxHeartbeats 32000000','open '+ns,
             'example : grid = (⟨-2,-2,11,11,4⟩ : TurmiteInterop.Replay.Frame) := by rfl']
    for t in Walk.times:
        x,y,h,cells = states[t]
        if any(not (-2 <= u < 9 and -2 <= v < 9) for u,v in cells):
            raise ValueError('Unexpected frame crossing at '+str(t))
        board = sum(c << (4*(u+2+11*(v+2))) for (u,v),c in cells.items())
        tests.append(f'example : at{t} = ⟨({x},{y}),.{FACES[h]},{board:#x}⟩ := by decide +kernel')
    tests.extend(panel_tests(states))
    tests += [
        'example : AtlasFrontier.Comparison.check band grid at211 at391 211 22 '
        '(fun _ => none) = false := by decide +kernel',
        'example : window.matchesPanel 4 band first at232 = false := by decide +kernel',
        'example : window.matchesPanel 4 band {first with code := first.code ^^^ 65536} '
        'at233 = false := by decide +kernel',
        'example : ({band with mask := 0xffffffffff} : TurmiteLean.Highways.Frontier.Zone).checked '
        'first last = false := by decide +kernel',
        'example : ({At291.band with drift := (1,1)} : TurmiteLean.Highways.Frontier.Zone).checked '
        'At291.first At291.last = false := by decide +kernel',
    ]
    check_axioms(HERE,['Thirteen.Exit'],names,'\n'.join(tests))
    print(f'Passed {len(names)} declaration checks, {len(Walk.times)} snapshots, three panels '
          'and five negative tests.')


def compare(states):
    text = run(HERE,'lake','env','lean','--run','ThirteenExport.lean',stdout=subprocess.PIPE).stdout
    row, = csv.DictReader(StringIO(text))
    with SURVEY.open() as f:
        ref, = (r for r in csv.DictReader(f) if r['rule']==Walk.word)
    if any(row[k]!=v for k,v in ref.items()) or row['clock']!='233':
        raise ValueError('Unexpected survey record')
    x,y,h,cells = states[233]
    raw = f'{x} {y} {h} -2 8 -2 8\n'.encode()+bytes(
        cells.get((i,j),0) for j in range(-2,9) for i in range(-2,9))
    if check_entry(row,raw)[9:12] != (32,93,59):
        raise ValueError('Changed forward-ray footprint')
    print('Survey and Atlas trace matched. Masked entry at 233 has 32 rays, '
          '93 comparisons and 59 distinct sites.')


def census(states):
    """Simulate the mirror directly. Mark a landing only if it is still in bounds."""
    board,visited = {},set()
    x = y = h = 0
    cuts = 0
    for t in range(184306):
        if t in states:
            u,v,g,tape = states[t]
            if (x,y,h,board)!=(-u,-v,(-g)%4,{(-a,-b):c for (a,b),c in tape.items()}):
                raise ValueError('Mirror mismatch at '+str(t))
        if t>=345 and (t-345)%180==0:
            n = (t-345)//180
            m = 4+2*n
            xs,ys = zip(*visited)
            if (len(visited),min(xs),max(xs),min(ys),max(ys),x,y)!=(
                    42+18*n,-m,2,-m,2,-m-1,2-m):
                raise ValueError('Changed board exit at '+str(t))
            cuts += 1
        if not (-2048 <= x < 2048 and -2048 <= y < 2048):
            break
        z = x,y
        visited.add(z)
        old = board.pop(z,0)
        if old+1<len(Walk.mirror):
            board[z] = old+1
        h = (h+(1 if Walk.mirror[old]=='R' else -1))%4
        x += (0,1,0,-1)[h]
        y += (-1,0,1,0)[h]
    if (cuts,t,x,y,len(visited))!=(1023,184305,-2049,-2046,18438):
        raise ValueError('Failed to recover the 4096-square census')
    print('Matched all 1,023 board sizes from 8 to 4,096 in steps of four. '
          'Last exit at 184,305 after 18,438 distinct sites.')


DRIVER = """
import json,runpy,sys
api = runpy.run_path('decide.py')
def unpack(row):
    x,y,h,cells = row
    return (x,y,h),{(a,b):c for a,b,c in cells}
for word,p,v,t,start,finish in json.load(sys.stdin):
    ant,cells = unpack(start)
    pose,tape = unpack(finish)
    expected = (*pose,format(api['cells_hash'](tape),'016x'),len(tape))
    data = dict(rule=word,cells=cells,ant=ant,t=t,ref=expected)
    actual,face,_ = api['run_ant'](word,cells,ant,p)
    if actual != tape or face != pose:
        raise ValueError('Upstream period endpoint mismatch at '+str(t))
    print(json.dumps(api['decide'](data,p,tuple(v))))
"""



def upstream(checkout,states):
    """Run the archived Python checker. These 471 starts are our own inputs."""
    def pinned(path,digest):
        raw = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+path])
        if sha256(raw).hexdigest()!=digest:
            raise ValueError('Unrecognised upstream file '+path)
        return raw

    scan = pinned('experiments/archive/2026-10-rulepat/results/census_scan.csv',
                  '6efaaef63c0c102fe8fbccdbdf4ef10baef9dc65ea1d952a40746bc68ef1a911')
    if scan.splitlines()[8068].decode().split(',')[:6] != [
            Walk.mirror,'184305','true','18438','2051','2051']:
        raise ValueError('Unexpected morphology scan at row 8069')
    table = pinned(ARCHIVE+'results/decide_all.csv',
                   'd8eff1e3c6a121441f6a64b46062673ca2ad4fa45f395a31e9160c3c9423ccb2')
    if any(row[0] in (Walk.word,Walk.mirror) for row in csv.reader(StringIO(table.decode()))):
        raise ValueError('Unexpected archived rectangle for this word or its mirror')
    checker = pinned(ARCHIVE+'scripts/decide.py',
                     'c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7')

    def convert(t):
        x,y,h,tape = states[t]
        return -x,-y,(-h)%4,[(-a,-b,c) for (a,b),c in tape.items()]

    starts = range(291+Walk.p)
    data = [[Walk.mirror,Walk.p,(-2,-2),t,convert(t),convert(t+Walk.p)] for t in starts]
    with TemporaryDirectory(prefix='thirteen-') as tmp:
        Path(tmp,'decide.py').write_bytes(checker)
        output = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                     stdout=subprocess.PIPE).stdout
    failures = Counter()
    for t,line in zip(starts,output.splitlines(),strict=True):
        answer = json.loads(line)
        if (answer['t'],answer['ok'],answer['oracle']) != (t,t >= 291,True):
            raise ValueError('Upstream comparison failed '+line)
        if t < 291:
            failures[answer['clause']] += 1
        xs,ys = zip(*[(-states[i][0],-states[i][1]) for i in range(t,t+Walk.p)])
        if answer['W'] != [min(xs),max(xs),min(ys),max(ys)]:
            raise ValueError('Unexpected departure box '+line)
        if t == 291:
            if answer['area'] != 40:
                raise ValueError('Unexpected area '+line)
            print('Original checker',line)
    if failures != {'a':175,'b':116}:
        raise ValueError('Unexpected distribution of original checker failures')
    print(Walk.mirror,'rejected 0–290, accepted 291 through 470')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='kernel replay of Thirteen.Exit and imports')
    parser.add_argument('--mcnamara',type=Path,metavar='CHECKOUT',
                        help='compare census data and run the digest-pinned McNamara checker')
    args = parser.parse_args()
    run(HERE,'lake','build','Thirteen.Exit','Frontier.Export')
    states = reconstruct(Walk)
    audit(states)
    compare(states)
    census(states)
    if args.mcnamara:
        upstream(args.mcnamara,states)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Thirteen.Exit')
