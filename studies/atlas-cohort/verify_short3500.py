"""Audit the four- or seven-path proofs, including all lag multipliers."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from generate_profiles import run as simulate
import generate_short3500 as gen
import generate_short3500_regions as regions
import generate_short3500_spatial as sites
from scan_spatial348 import classify,geometry
from verify_frontier import HERE,check_axioms,run
from verify_gaps import COMMON
from verify_short30 import export,records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare as compare_regular
from verify_twelve import ARCHIVE


def failures(m):
    """All failed offset ranges, excluding the right endpoint."""
    if m<=23:
        return []
    if m==24:
        return [(524,566),(756,798)]
    if m==25:
        return [(60,102),(292,798)]
    if m==26:
        return [(0,798),(862,928),(988,1030)]
    return [(0,1030)]


def compare(rows,checkout):
    if checkout is None:
        return
    compare_regular(rows,checkout)
    count = sum(2*(int(r['delay'])+4) for r in rows)
    source = (checkout/ARCHIVE/'scripts/decide.py').read_bytes()
    if sha256(source).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected archived checker')
    multipliers = [2,22,23,24,25,26,27,28,41]
    times = sorted({i for m in multipliers for pair in failures(m) for b in pair for i in (b-1,b)})
    table = {m:[(3242097+i,i>=0 and not any(a<=i<b for a,b in failures(m))) for i in times]
             for m in multipliers}
    count += 2*len(multipliers)*len(times)
    with TemporaryDirectory() as directory:
        Path(directory,'decide.py').write_bytes(source)
        run(directory,sys.executable,'-I','-B','-u','-c',COMMON+f"""
for m,tests in {table!r}.items():
    test('LLRLRRLLLRLRR',232*m,(-2*m,-2*m),tests,(1,-1))
""")
    print('Confirmed external check for',count,'tests.')



def check_marks():
    """Recover physical cells after orienting the drift by (x,y) ↦ (−y,−x)."""
    path,before,_,_,_ = simulate(regions.EXCEPTION,3242097,232)
    limit = max(x-y for x,y in path)
    marked = {(-y,-x) for (x,y),color in before.items() if color and
              x<=-113 and y<=73 and x-y>limit}
    frontier = []
    for x,y in sorted(marked,key=lambda z:(z[0],-z[1])):
        if not frontier or y>frontier[-1][1]:
            frontier.append((x,y))
    physical = [(-y,-x) for x,y in frontier]
    if (limit!=-175 or len(marked)!=388 or
            physical!=[(-113,10),(-117,8),(-119,6),(-120,1),(-121,0)]):
        raise ValueError('Incorrect dominating marks')
    # From the sixth cycle the low edge has passed every mark.
    for i in range(232*5):
        window = [(-path[t%232][1]+2*(t//232),-path[t%232][0]+2*(t//232))
                  for t in range(i,i+232)]
        high,low = max(x for x,_ in window),min(y for _,y in window)
        for m in [*range(1,28),41]:
            hit = any(y>=low and x<=high+2*(m-1)+2*m*((y-low)//(2*m)) for x,y in frontier)
            if hit!=any(a<=i<b for a,b in failures(m)):
                raise ValueError(('Multiplier transition mismatch',i,m))
    print('Recovered',len(frontier),'dominating cells from',len(marked),'marked cells.')


def regenerate(pilot,atlas):
    def match(file,source):
        data = source.encode()
        if len(data)>=50*2**20 or file.read_bytes()!=data:
            raise ValueError('Oversize or changed file '+str(file))
    for file,source in gen.files(pilot):
        match(file,source)
    for file,source in regions.files(pilot):
        match(file,source)
    proposed = {}
    for file,source,profile in sites.files(pilot):
        match(file,source)
        proposed[file.stem.removeprefix('Sites')] = profile
    rows = records('short3500-verified.csv')[:4 if pilot else 7]
    if [r['rule'] for r in rows]!=list(proposed):
        raise ValueError('Changed profile order')
    catalogue = geometry(atlas.parent) if atlas else None
    for row in rows:
        p = classify(row)
        if catalogue and p['edges']!=catalogue[row['rule']]:
            raise ValueError('Incorrect drawing repeat for '+row['rule'])
        if proposed[row['rule']]!=tuple(p[k] for k in ('multiplicity','phases','forced')):
            raise ValueError('Incorrect spatial periods for '+row['rule'])
    check_marks()


def audit(pilot,fresh,atlas,checkout):
    regenerate(pilot,atlas)
    roster = gen.inputs(pilot)
    modules = ['Short3500.Pilot' if pilot else 'Short3500']
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short3500PilotExport' if pilot else 'Short3500Export','short3500-verified.csv',
                  4 if pilot else None)
    validate(rows,atlas=atlas,roster=roster)
    out,pairs = measure(rows)
    expected = {(0,0):2,(1,0):2} if pilot else {(0,0):4,(1,0):3}
    if pairs or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot']+['AtlasFrontier.Short3000.'+n for n in
                       ('forward','closed','powered','clear_spectrum')]
    names += ['AtlasFrontier.Short700.Pieces.pieces','AtlasFrontier.Short700.Pieces.certify',
              'AtlasFrontier.LastFailure.Path.append']
    names += [r['rule']+'.'+s for r in roster for s in
              ('checked'+str(r['T']),'traced','evidence','proved','spectrum')]
    names += ['Sites.'+r['rule']+'.stages' for r in rows]
    names += ['Compare.'+n for n in ('exchanged','early_bound','inclusion','strict','equal','earlier')]
    names += [regions.EXCEPTION+'.'+n for n in ('covered','cutoff','bounded','lower','exterior',
              'solver','schedule','downward','common','twenty_four','twenty_five','twenty_six',
              'loss','gaps')]
    examples = """
open AtlasFrontier.Short3500 AtlasFrontier.LastFailure AtlasFrontier.Short1600
example : ¬ ∃ q v, Good LLLRLLRLRRRLLL.band.word 3100486 q v :=
  fun h => (by decide : ¬ (3100487 ≤ 3100486)) ((LLLRLLRLRRRLLL.proved.any_rectangle _).mp h)
example : Spatial.Stages Sites.LLLRLLRLRRRLLL.word (-2,-1) 2 2 2 2 :=
  Sites.LLLRLLRLRRRLLL.stages
open AtlasFrontier.Short3500.LLRLRRLLLRLRR
example : Pass 24 (3242097+523) := (twenty_four _).mpr (by decide)
example : ¬ Pass 24 (3242097+524) :=
  fun h => (by decide : ¬ (524 < 524 ∨ 566 ≤ 524 ∧ 524 < 756 ∨ 798 ≤ 524))
    ((twenty_four 524).mp h)
example : Pass 26 (3242097+798) := (twenty_six _).mpr (by decide)
example : ∀ m, 0 < m → (Compare.P224 2409 m ↔ Compare.P232 2409 m) :=
  (Compare.equal 2409).mpr (by decide)
"""
    if not pilot:
        names += ['roster','census','recorded','ordinary','passing','counted','no_pairs','not_last',
                  'longest','spatial_order','spatial_reductions','every_profile','simple','marked',
                  'order','spectrum','powers','downward','simultaneous','late_walk']
    reports = [n if n.startswith('AtlasFrontier.') else 'AtlasFrontier.Short3500.'+n for n in names]
    check_axioms(HERE,modules,reports,examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true',help='only the initial four')
    parser.add_argument('--fresh',action='store_true',help='replay imported dependencies as well')
    parser.add_argument('--atlas',type=Path,help='pinned data/highways.csv with adjacent shape files')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider)
