"""Audit the seven- or thirteen-path proofs, including all lag multipliers."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from generate_profiles import run as simulate
import generate_short3000 as gen
import generate_short3000_regions as regions
import generate_short3000_spatial as sites
from scan_spatial348 import classify,geometry
from verify_frontier import HERE,check_axioms,run
from verify_gaps import COMMON
from verify_short30 import export,records
from verify_short38 import measure
from verify_short62 import validate
from verify_short350 import compare as compare_regular
from verify_twelve import ARCHIVE


def failures(m):
    """Half-open failed ranges for the period 224 walk."""
    if m<=18:
        return [(0,252)]
    if m==19:
        return [(0,252),(315,535),(539,759),(1285,1289)]
    if m==20:
        return [(0,759),(987,1289)]
    if m==21:
        return [(0,759),(763,1289)]
    if m<=23:
        return [(0,1289)]
    if m==24:
        return [(0,1289),(1957,1961),(2181,2185),(2405,2409)]
    if m==25:
        return [(0,1289),(1733,2409)]
    if m==26:
        return [(0,1289),(1509,2409)]
    return [(0,2409)]


def longer_lags(checkout):
    source = (checkout/ARCHIVE/'scripts/decide.py').read_bytes()
    if sha256(source).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected archived checker')
    multipliers = [2,17,18,19,20,21,22,23,24,25,26,27,41]
    times = sorted({i for m in multipliers for pair in failures(m) for b in pair for i in (b-1,b)})
    table = {m:[(2855905+i,i>=0 and not any(a<=i<b for a,b in failures(m))) for i in times]
             for m in multipliers}
    count = 2*len(multipliers)*len(times)
    with TemporaryDirectory() as directory:
        Path(directory,'decide.py').write_bytes(source)
        run(directory,sys.executable,'-I','-B','-u','-c',COMMON+f"""
for m,tests in {table!r}.items():
    test('LLRLRRLRLLLRR',224*m,(2*m,2*m),tests,(1,-1))
""")
    print('Confirmed',count,'additional checks at every multiplier transition.')
    return count


def compare(rows,checkout):
    """Test the printed walks and their mirrors with McNamara's archived decider."""
    if checkout is None:
        return
    compare_regular(rows,checkout)
    count = sum(2*(int(r['delay'])+4) for r in rows)
    if any(r['rule']=='LLRLRLLLLRLRRR' for r in rows):
        source = (checkout/ARCHIVE/'scripts/decide.py').read_bytes()
        if sha256(source).hexdigest()!='c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
            raise ValueError('Unexpected archived checker')
        multipliers = [2,9,10,11,23]
        tests = [(2909442+i,i>=3) for i in
                 (-1,0,1,2,3,4,5,87,88,219,220,221,222,263,264,265,266,267,528)]
        count += 2*len(multipliers)*len(tests)
        with TemporaryDirectory() as directory:
            Path(directory,'decide.py').write_bytes(source)
            run(directory,sys.executable,'-I','-B','-u','-c',COMMON+f"""
for m in {multipliers!r}:
    test('LLRLRLLLLRLRRR',264*m,(2*m,-2*m),{tests!r},(1,-1))
""")
    if any(r['rule']==regions.EXCEPTION for r in rows):
        count += longer_lags(checkout)
    print('Confirmed external check for',count,'tests.')


def check_marks():
    """Recover the nine dominating cells from a separate physical replay."""
    path,before,_,_,_ = simulate(regions.EXCEPTION,2855905,224)
    limit = max(x-y for x,y in path)
    marked = {(x,y) for (x,y),color in before.items() if color and
              x>=-63 and y>=101 and x-y>limit}
    # Ordered by increasing x, retain exactly the new highest y values.
    front = []
    for x,y in sorted(marked,key=lambda z:(z[0],-z[1])):
        if not front or y>front[-1][1]:
            front.append((x,y))
    if limit!=-155 or front!=[(-16,103),(-14,105),(-8,109),(-7,110),(8,111),
                             (9,116),(10,117),(11,118),(13,120)]:
        raise ValueError('Incorrect dominating marks')
    # Inspect every remaining offset in the first eleven cycles after observation.
    # For these positive drifts all later sweeps start above every mark.
    for i in range(252,224*11):
        window = [(path[t%224][0]+2*(t//224),path[t%224][1]+2*(t//224))
                  for t in range(i,i+224)]
        high,low = max(x for x,_ in window),min(y for _,y in window)
        for m in [*range(1,28),41]:
            hit = any(y>=low and x<=high+2*(m-1)+2*m*((y-low)//(2*m)) for x,y in front)
            if hit!=any(a<=i<b for a,b in failures(m)):
                raise ValueError(('Multiplier transition mismatch',i,m))
    print('Recovered',len(front),'dominating cells from',len(marked),'marked cells.')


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
    rows = records('short3000-verified.csv')[:7 if pilot else 13]
    if [r['rule'] for r in rows]!=list(proposed):
        raise ValueError('Changed profile order')
    catalogue = geometry(atlas.parent) if atlas else None
    for row in rows:
        p = classify(row)
        if catalogue and p['edges']!=catalogue[row['rule']]:
            raise ValueError('Incorrect drawing repeat for '+row['rule'])
        if proposed[row['rule']]!=tuple(p[k] for k in ('multiplicity','phases','forced')):
            raise ValueError('Incorrect spatial periods for '+row['rule'])
    if not pilot:
        check_marks()


def audit(pilot,fresh,atlas,checkout):
    regenerate(pilot,atlas)
    roster = gen.inputs(pilot)
    modules = (['Short3000.Pilot']+['Short3000.'+prefix+r['rule'] for prefix in
               ('Region','Sites') for r in roster]) if pilot else ['Short3000']
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short3000PilotExport' if pilot else 'Short3000Export','short3000-verified.csv',
                  7 if pilot else None)
    validate(rows,atlas=atlas,roster=roster)
    out,pairs = measure(rows)
    expected = {(0,0):2,(1,0):5} if pilot else {(0,0):6,(1,0):7}
    if pairs or out!=expected:
        raise ValueError('Unexpected paired slide or changing period boundary')
    names = ['pilot','Direction.of_x','Direction.eventual','Direction.axial','forward','closed','powered','clear_spectrum']
    names += ['AtlasFrontier.Short700.Pieces.pieces','AtlasFrontier.Short700.Pieces.certify',
              'AtlasFrontier.LastFailure.Path.append']
    names += [r['rule']+'.'+s for r in roster for s in
              ('checked'+str(r['T']),'traced','evidence','proved','spectrum')]
    names += ['Sites.'+r['rule']+'.stages' for r in rows]
    examples = """
open AtlasFrontier.Short3000 AtlasFrontier.LastFailure AtlasFrontier.Short1600
example : ¬ ∃ q v, Good LLRRRRLRLLLLR.band.word 2574915 q v :=
  fun h => (by decide : ¬ (2574916 ≤ 2574915)) ((LLRRRRLRLLLLR.proved.any_rectangle _).mp h)
example : Direction.Levels Sites.LLRRRRLRLLLLR.word (0,-1) 2 1 1 1 :=
  Sites.LLRRRRLRLLLLR.stages
"""
    if not pilot:
        names += ['roster','census','recorded','ordinary','passing','counted','no_pairs','not_last',
                  'longest','spatial_order','spatial_reductions','every_profile','simple','marked',
                  'order','spectrum','powers','downward','simultaneous','late_walk']
        names += ['Neighbour.'+n for n in ('one_turn','columns','all_after','old_only','new_only')]
        names += [regions.EXCEPTION+'.'+n for n in ('covered','cutoff','bounded','three_nineteen',
                  'three_twenty_four','exterior','solver','schedule','downward','common','nineteen',
                  'twenty_four','loss','gaps')]
        examples += """
open AtlasFrontier.Short3000.LLRLRRLRLLLRR
example : Pass 19 (2855905+535) := (nineteen _).mpr (by decide)
example : ¬ Pass 19 (2855905+539) :=
  fun h => (by decide : ¬ (252 ≤ 539 ∧ 539 < 315 ∨ 535 ≤ 539 ∧ 539 < 539 ∨
    759 ≤ 539 ∧ 539 < 1285 ∨ 1289 ≤ 539)) ((nineteen 539).mp h)
example : Pass 24 (2855905+2409) := (twenty_four _).mpr (by decide)
"""
    reports = [n if n.startswith('AtlasFrontier.') else 'AtlasFrontier.Short3000.'+n for n in names]
    check_axioms(HERE,modules,reports,examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true',help='only the initial seven')
    parser.add_argument('--fresh',action='store_true',help='replay imported dependencies as well')
    parser.add_argument('--atlas',type=Path,help='pinned data/highways.csv with adjacent shape files')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider)
