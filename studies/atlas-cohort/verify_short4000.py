"""Audit three or eight blank replays, paired slides and all-lag tests."""
import argparse
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from generate_profiles import run as simulate
import generate_short4000 as gen
import generate_short4000_regions as regions
import generate_short4000_schedules as schedules
import generate_short4000_spatial as sites
from scan_spatial348 import classify,geometry
from verify_frontier import HERE,check_axioms,run
from verify_gaps import COMMON
from verify_short30 import export,records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare as compare_regular
from verify_twelve import ARCHIVE

SLIDES = {'LLRRLLRRRLRLL':[14,144,270]}


def failed(bands,m,i):
    for left,right,ranges in bands:
        if left<=m and (not right or m<=right):
            return any(a<=i<b for a,b in ranges)
    raise ValueError('Uncovered multiplier')


def probes(row):
    word = row['rule']
    t,p,x,y,h = (int(row[k]) for k in ('clock','period','dx','dy','delay'))
    if word in schedules.PROPOSALS:
        bands = schedules.PROPOSALS[word][-1]
        multipliers = {m for l,r,_ in bands for m in (l,r) if m>1} | {41}
    else:
        bands = [(1,0,[(0,h)])]
        multipliers = {2,5}
    edges = {b for _,_,ranges in bands for pair in ranges for b in pair}
    offsets = {j for i in edges for j in (i-1,i)} | {h+1,h+p}
    offsets.update(j for i in SLIDES.get(word,[]) for j in (i,i+1))
    for m in sorted(multipliers):
        times = [(t+i,i>=0 and not failed(bands,m,i)) for i in sorted(offsets)]
        yield word,p*m,(x*m,y*m),times


def compare(rows,checkout):
    """Run McNamara's archived checker on both orientations, including band boundaries."""
    if checkout is None:
        return
    compare_regular(rows,checkout)
    count = sum(2*(int(r['delay'])+4) for r in rows)
    source = (checkout/ARCHIVE/'scripts/decide.py').read_bytes()
    if sha256(source).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected archived checker')
    tests = [probe for r in rows for probe in probes(r)]
    count += sum(2*len(times) for _,_,_,times in tests)
    with TemporaryDirectory() as directory:
        Path(directory,'decide.py').write_bytes(source)
        run(directory,sys.executable,'-I','-B','-u','-c',COMMON+f"""
for w,p,delta,times in {tests!r}:
    test(w,p,delta,times,(1,-1))
""")
    print('Confirmed external check for',count,'tests.')


def check_marks(rows):
    """Recover the marks from the blank board and test all offsets for sample lags."""
    if set(schedules.PROPOSALS)!=regions.EXCEPTIONS:
        raise ValueError('Inconsistent division between tests')
    total = extreme = 0
    for row in rows:
        w = row['rule']
        if w not in schedules.PROPOSALS:
            continue
        t,p,x,y,h = (int(row[k]) for k in ('clock','period','dx','dy','delay'))
        axis,_,marks,cycles,bands = schedules.PROPOSALS[w]
        path,before,_,_,_ = simulate(w,t,p)
        g = gcd(x,y)
        u = abs(x*y)//g
        swap = axis.split(',')[6]=='true'

        def orient(z):
            a = z[0]*(1 if x>0 else -1)*abs(y)//g
            b = z[1]*(1 if y>0 else -1)*abs(x)//g
            return (b,a) if swap else (a,b)

        points = list(map(orient,path))
        limit = max(a-b for a,b in points)
        extended = [(a+j*u,b+j*u) for j in range(cycles+1) for a,b in points]
        left = min(a for a,_ in extended[h:h+p])
        bottom = min(b for _,b in extended[h:h+p])
        marked = {}
        for z,color in before.items():
            a,b = orient(z)
            if color and left<=a and bottom<=b and a-b>limit:
                marked[a,b] = z
        frontier = []
        for a,b in sorted(marked,key=lambda z:(z[0],-z[1])):
            if not frontier or b>frontier[-1][1]:
                frontier.append((a,b))
        if [marked[z] for z in frontier]!=marks:
            raise ValueError('Incorrect dominating marks for '+w)
        total += len(marked)
        extreme += len(frontier)
        for i in range(h,p*cycles):
            window = extended[i:i+p]
            high = max(a for a,_ in window)
            low = min(b for _,b in window)
            for m in [*range(1,bands[-1][0]+1),41]:
                hit = any(b>=low and a<=high+u*(m-1)+u*m*((b-low)//(u*m)) for a,b in frontier)
                if hit!=failed(bands,m,i):
                    raise ValueError(('Multiplier transition mismatch',w,i,m))
    if (extreme,total)!=((22,1446) if len(rows)==3 else (24,1482)):
        raise ValueError('Wrong number of marked cells')
    print('Recovered',extreme,'dominating cells from',total,'marked cells.')


def regenerate(pilot,atlas):
    def match(file,source):
        data = source.encode()
        if len(data)>=50*2**20 or file.read_bytes()!=data:
            raise ValueError('Oversize or changed file '+str(file))
    for batch in (gen,regions,schedules):
        for file,source in batch.files(pilot):
            match(file,source)
    proposed = {}
    for file,source,profile in sites.files(pilot):
        match(file,source)
        proposed[file.stem.removeprefix('Sites')] = profile
    rows = records('short4000-verified.csv')[:3 if pilot else 8]
    if [r['rule'] for r in rows]!=list(proposed):
        raise ValueError('Changed profile order')
    catalogue = geometry(atlas.parent) if atlas else None
    for row in rows:
        p = classify(row)
        if catalogue and p['edges']!=catalogue[row['rule']]:
            raise ValueError('Incorrect drawing repeat for '+row['rule'])
        if proposed[row['rule']]!=tuple(p[k] for k in ('multiplicity','phases','forced')):
            raise ValueError('Incorrect spatial periods for '+row['rule'])
    check_marks(rows)


def audit(pilot,fresh,atlas,checkout):
    regenerate(pilot,atlas)
    roster = gen.inputs(pilot)
    modules = ['Short4000.Pilot' if pilot else 'Short4000']
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short4000PilotExport' if pilot else 'Short4000Export','short4000-verified.csv',
                  3 if pilot else None)
    validate(rows,atlas=atlas,roster=roster)
    out,pairs = measure(rows)
    expected = {(0,0):2,(1,0):1} if pilot else {(0,0):5,(1,0):2,(0,3):1}
    if pairs!=({} if pilot else SLIDES) or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot','AtlasFrontier.Short700.Pieces.pieces','AtlasFrontier.Short700.Pieces.certify',
             'AtlasFrontier.LastFailure.Path.append']
    names += [r['rule']+'.'+s for r in roster for s in
              ('checked'+str(r['T']),'traced','evidence','proved','spectrum')]
    names += ['Sites.'+r['rule']+'.stages' for r in rows]
    names += [r['rule']+'.'+s for r in rows if r['rule'] in schedules.PROPOSALS for s in
              ('covered','cutoff','bounded','loss_test','exterior','solver','schedule',
               'downward','common','loss','gaps')]
    names += ['LLRRRLRLRLLRLRLL.'+n for n in ('first_eight','interruptions','edges_at','witness_iff',
              'cover_cycle','sufficient','minimum_witnesses')]
    examples = """
open AtlasFrontier.Short4000 AtlasFrontier.LastFailure AtlasFrontier.Short1600
example : ¬ ∃ q v, Good LRRRRRLRRLLRLR.band.word 3633329 q v :=
  fun h => (by decide : ¬ (3633330 ≤ 3633329)) ((LRRRRRLRRLLRLR.proved.any_rectangle _).mp h)
example : Spatial.Stages Sites.LRLLRLRLRLLLL.word (11,-3) 1 1 1 1 :=
  Sites.LRLLRLRLRLLLL.stages
open AtlasFrontier.Short4000.LLRRRLRLRLLRLRLL
example : Pass 8 (3595334+1009) := (schedule 1009 8 (by decide)).mpr (by decide)
example : ¬ Pass 8 (3595334+1010) :=
  fun h => (by decide : ¬ (5850 ≤ 1010 ∨ 8 ≤ ceiling 1010))
    ((schedule 1010 8 (by decide)).mp h)
example : Pass 8 (3595334+1948) := (schedule 1948 8 (by decide)).mpr (by decide)
"""
    if not pilot:
        names += ['AtlasFrontier.Short3000.'+n for n in
                  ('forward','closed','powered','clear_spectrum')]
        names += ['LLRRLLRRRLRLL.'+n for n in ('at14','at144','at270','slides','sides')]
        names += ['LLRLRLLLRLRLRRRR.'+n for n in ('timing','first','located','discrepancies','doubled')]
        names += ['roster','census','recorded','exception','passing','counted','accounting',
                  'filled','not_last','longest','spatial_order','spatial_reductions','every_profile',
                  'simple','law1070','law1962','law148','law228','order','spectrum','powers',
                  'downward','simultaneous']
        examples += """
example : Spatial.Stages Sites.LLRLRLLLRRRLRLLL.word (1,-1) 6 6 6 3 :=
  Sites.LLRLRLLLRRRLRLLL.stages
"""
    reports = [n if n.startswith('AtlasFrontier.') else 'AtlasFrontier.Short4000.'+n for n in names]
    check_axioms(HERE,modules,reports,examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true',help='only the initial three')
    parser.add_argument('--fresh',action='store_true',help='replay imported dependencies as well')
    parser.add_argument('--atlas',type=Path,help='pinned data/highways.csv with adjacent shape files')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider)
