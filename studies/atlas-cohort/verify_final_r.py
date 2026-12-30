"""Check the final-R contrast against Lean, the pinned traces and optionally McNamara."""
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
from verify_pair259 import FACES, reconstruct
from verify_thirteen import DRIVER
from verify_twelve import ARCHIVE, REV


@dataclass(frozen=True)
class Case:
    label: str
    word: str
    p: int
    dx: int
    events: int
    rectangle: int
    times: tuple
    trace: str

    @property
    def sample(self):
        return self.rectangle + self.p


CASES = (
    Case('Short','LLRRRLRLLRLLLRR',326,7,334,355,
         (124,125,332,333,334,354,355,452,620,625,658,659,660,681),
         '7d1b7be9fc9b840efcccfa5aa82b7d4e1c81270c750c0addef1dc82450ea85e6'),
    Case('Long','LLRRRLRLLRLLLRRR',386,-7,275,275,
         (124,125,273,274,275,338,645,654,659,660,661),
         'b43d881e0a4604689f8b298d269ffe6bce9a737894923e8b2b2dbe8792c52c27'),
)


# This boundary example is already counted in the original 3,171.
LLR = Case('LLR','LLR',18,-1,39,56,(37,38,39,55,56,57,69,74),
           'cf7e920e757b42692d31383014dd36c8bb791fce2a0d64c8994ddba5c42d2145')


def box(states,start,stop):
    xs,ys = zip(*(states[i][:2] for i in range(start,stop)))
    return min(xs),max(xs),min(ys),max(ys)


def panel_tests(case,states):
    for prefix,t in (('',case.events),('Full.',case.rectangle)):
        visits = Counter(states[i][:2] for i in range(t,t+case.p))
        west,east,south,north = box(states,t,t+case.p)
        width,height = east-west+1,north-south+1
        cells = [(west+i,south+j) for j in range(height) for i in range(width)]
        # Forward copies of the actual departures, without merging parallel residue classes.
        rays = {(x+k*case.dx,y-k*7) for x,y in visits for k in range(height)}
        mask = sum(1<<i for i,z in enumerate(cells) if prefix or z in rays)
        frame = f'⟨{west},{south},{width},{height}⟩'
        yield f'example : {prefix}band.frame = {frame} ∧ {prefix}band.mask = {mask:#x} := ⟨rfl,rfl⟩'
        for label,step in (('first',t),('last',t+case.p)):
            x,y,h,_ = states[step]
            code = sum((states[t][3].get(z,0)+(step != t)*visits[z]) << (8*i)
                       for i,z in enumerate(cells))
            yield f'example : {prefix}{label} = ⟨({x},{y}),.{FACES[h]},{code:#x}⟩ := by decide +kernel'


def audit(walks):
    paths = [HERE/f'{f}.lean' for f in ('FinalR','FinalRExport','Corner/Reduction','Corner/Region','Corner/Permanent')]
    for file in paths+list((HERE/'FinalR').glob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     file.read_text()):
            raise ValueError('Unexpected dependency in '+str(file))
    names = []
    for prefix,items in {
        'Classified': 'allowed',
        'Translation.Join': 'positions_iff events_iff position_lags pose_lags turn_lags event_lags rectangles',
        'Rectangle': ('divisor axis_exists free_half_plane permanent permanent_iff hull_exists agreement sweep_agreement sweep_subset reduce_lag region_hull '
                      'region_active eventually_zero of_region forced_corner excludes_conflict'),
        'FinalR': 'appended coupling small_phases common same_tape first_write split short long contrast Clocks.mirror',
        'FinalR.LLR': ('clock first_box Full.certificate first_region last_region early_cover '
                       'early_success mark blocked rectangles counterexamples'),
        'FinalR.Short': 'conflicts skipped obstruction',
    }.items():
        names.extend('AtlasFrontier.'+prefix+'.'+n for n in items.split())
    tests = ['set_option maxRecDepth 65536','set_option maxHeartbeats 32000000',
             'open AtlasFrontier AtlasFrontier.FinalR']
    for case,states in zip(CASES,walks,strict=True):
        ns = 'AtlasFrontier.FinalR.'+case.label
        names.extend(ns+'.'+n for n in ('primitive evidence cutoff match_panel entry classified result '
                      'Full.entry Full.certificate clock region rectangles').split())
        tests.extend(['section','open '+ns])
        a,b,c,d = box(states,0,max(case.times)+1)
        tests.append(f'example : grid = (⟨{a},{c},{b-a+1},{d-c+1},4⟩ : TurmiteInterop.Replay.Frame) := rfl')
        for t in case.times:
            names.append(ns+'.seg'+str(t))
            x,y,h,tape = states[t]
            board = sum(k << (4*(i-a+(b-a+1)*(j-c))) for (i,j),k in tape.items())
            tests.append(f'example : at{t} = ⟨({x},{y}),.{FACES[h]},{board:#x}⟩ := by decide +kernel')
        tests.extend(panel_tests(case,states))
        tests.extend([
            f'example : window.matchesPanel 4 band first at{case.events-1} = false := by decide +kernel',
            'example : ({Full.band with drift := (1,1)} : TurmiteLean.Highways.Frontier.Zone).checked '
            'Full.first Full.last = false := by decide +kernel',
            f'example : ¬ ∃ U, Rectangle band.word {case.rectangle-1} {case.p*3} ({case.dx*3},-21) U := '
            f'fun h => (by decide : ¬ {case.rectangle} ≤ {case.rectangle-1}) ((rectangles _ _ _).mp h).1',
            'end'])
    tests += [
        'example : ({Short.band with mask := 2^156-1} : TurmiteLean.Highways.Frontier.Zone).checked '
        'Short.first Short.last = false := by decide +kernel',
        'example : ∃ U, Rectangle Long.band.word 275 772 (-14,-14) U := '
        '(Long.rectangles _ _ _).mpr ⟨by decide,2,by decide,rfl,rfl⟩']
    check_axioms(HERE,['FinalR'],names,'\n'.join(tests))
    print('Checked',len(names),'declarations, 25 snapshots, four panels and seven negative tests.')


def compare(walks):
    out = run(HERE,'lake','env','lean','--run','FinalRExport.lean',stdout=subprocess.PIPE).stdout
    with SURVEY.open() as f:
        source = {r['rule']:r for r in csv.DictReader(f)}
    for case,states,row in zip(CASES,walks,csv.DictReader(StringIO(out)),strict=True):
        if any(row[k]!=v for k,v in source[case.word].items()) or row['clock']!=str(case.events):
            raise ValueError('Unexpected export for '+case.word)
        a,b,c,d = box(states,0,max(case.times)+1)
        x,y,h,tape = states[case.events]
        raw = f'{x} {y} {h} {a} {b} {c} {d}\n'.encode()+bytes(
            tape.get((i,j),0) for j in range(c,d+1) for i in range(a,b+1))
        print(case.word,'matched trace and survey. Rays, comparisons, distinct sites',check_entry(row,raw)[9:12])
    def obs(state):
        x,y,h,tape = state
        return (x,y,h,tape.get((x,y),0))
    first,second = walks
    if (next(t for t in first if first[t]!=second[t])!=121 or
            next(t for t in first if obs(first[t])!=obs(second[t]))!=124 or
            next(t for t in first if first[t][:2]!=second[t][:2])!=125):
        raise ValueError('Changed first disagreement')


def boundary_checker(tmp):
    # Check LLR through 73 at lag 18 and through 56 at lag 36.
    # Run the mirror separately, with its horizontal coordinate reflected.
    states = reconstruct(LLR)
    for sign,word in ((1,'LLR'),(-1,'RRL')):
        rows = {t:(sign*x,-y,(sign*h)%4,[(sign*u,-v,k) for (u,v),k in board.items()])
                for t,(x,y,h,board) in states.items()}
        for m in (1,2):
            starts = range(74) if m==1 else range(57)
            data = [[word,18*m,(-m*sign,m),t,rows[t],rows[t+18*m]] for t in starts]
            out = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                      stdout=subprocess.PIPE).stdout
            passed = 0
            for t,line in zip(starts,out.splitlines(),strict=True):
                r = json.loads(line)
                ok = (m==1 and 39<=t<=51) or t>=56
                if ((r['t'],r['oracle'],r['ok'])!=(t,True,ok) or
                        r['W']!=list(box(rows,t,t+18*m))):
                    raise ValueError('Boundary disagreement '+line)
                passed += r['ok']
            print('Boundary',word,'lag',18*m,'accepted',passed,'of',len(starts))


def upstream(checkout,walks):
    """Fresh inputs for the archived decider in its coordinates, with both chiralities."""
    checker = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+ARCHIVE+'scripts/decide.py'])
    if sha256(checker).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected upstream checker')
    with TemporaryDirectory(prefix='final-r-') as tmp:
        Path(tmp,'decide.py').write_bytes(checker)
        boundary_checker(tmp)
        for case,states in zip(CASES,walks,strict=True):
            for sign in (1,-1):
                word = case.word if sign==1 else case.word.translate(str.maketrans('LR','RL'))
                rows = {t:(sign*x,-y,(sign*h)%4,[(sign*u,-v,k) for (u,v),k in board.items()])
                        for t,(x,y,h,board) in states.items()}
                data = [[word,case.p,(sign*case.dx,7),t,rows[t],rows[t+case.p]]
                        for t in range(case.sample)]
                out = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                          stdout=subprocess.PIPE).stdout
                counts = Counter()
                for t,line in zip(range(case.sample),out.splitlines(),strict=True):
                    r = json.loads(line)
                    if ((r['t'],r['oracle'],r['ok'])!=(t,True,t>=case.rectangle) or
                            r['W']!=list(box(rows,t,t+case.p)) or
                            (case.events<=t<case.rectangle and r.get('clause')!='b')):
                        raise ValueError('Upstream disagreement '+line)
                    counts[r.get('clause','accepted')] += 1
                print('Pinned checker',word,dict(counts))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='replay FinalR and its imports')
    parser.add_argument('--mcnamara',type=Path,metavar='CHECKOUT',help='test the digest-pinned original decider')
    args = parser.parse_args()
    run(HERE,'lake','build','FinalR','Frontier.Export')
    walks = tuple(map(reconstruct,CASES))
    compare(walks)
    reconstruct(LLR)
    if args.mcnamara:
        upstream(args.mcnamara,walks)
    audit(walks)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','FinalR')
