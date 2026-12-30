"""Audit 11 then 30 new flexible paths, one rigid path and the period-46 comparison."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess

import generate_short30 as gen
from verify_frontier import HERE, check_axioms, run
from verify_gaps import decider
from verify_short38 import measure
from verify_short62 import validate, compare

OLD = 'LLRRLRLRRLL'
NEW = OLD + 'R'
LONG = 'LLRRRLRRRLRLLLL'


def records(name):
    with (HERE/name).open() as f:
        return list(csv.DictReader(f))


def export(script, reference, limit=None):
    raw = run(HERE,'lake','env','lean','--run',script+'.lean',stdout=subprocess.PIPE).stdout
    saved = (HERE/reference).read_text()
    if limit is not None:
        saved = ''.join(saved.splitlines(keepends=True)[:limit+1])
    if raw!=saved:
        raise ValueError('Proof export differs from '+reference)
    return list(csv.DictReader(StringIO(raw)))


def contrast():
    """Independent physical replay using complex positions and directions."""
    def replay(word, t):
        z, d = 0j, 1j
        tape, out, snapshots = {}, [], []
        for j in range(t+2*46):
            a = tape.get(z,0)
            if j >= t-1:
                out.append((z,d,a))
            if j in (t+5,t+5+46):
                snapshots.append(tape.copy())
            tape[z] = (a+1)%len(word)
            d *= 1j if word[a]=='L' else -1j
            z += d
        return out,snapshots
    a,_ = replay(OLD,12275)
    b,snapshots = replay(NEW,54889)
    if (a[0][2],b[0][2])!=(6,7) or any(
            (-1-9j-z,-d,x)!=obs for (z,d,x),obs in zip(a[1:],b[1:])):
        raise ValueError('Incorrect alignment of the period-46 readings')
    used = {e[0] for e in b[6:6+46]}
    xs,ys = [z.real for z in used],[z.imag for z in used]
    if (len(used),min(xs),min(ys),max(xs),max(ys))!=(22,-20,-15,-15,-11):
        raise ValueError('Incorrect departure set')
    before,after = snapshots
    box = {complex(x,y) for x in range(-20,-14) for y in range(-15,-10)}
    hidden = {z for z in box if before.get(z,0)!=after.get(z-1-1j,0)}
    if hidden!={-16-11j,-15-11j} or used & hidden:
        raise ValueError('Incorrect list of hidden conflicts')


def geometry(rows,combined):
    out,pairs = measure(rows)
    if out!={(0,0):15,(1,0):13,(0,1):2} or pairs!={NEW:[4],LONG:[962]}:
        raise ValueError('Incorrect list of paired slides')
    old = []
    for n in (62,38,26,25):
        old += records(f'short{n}-verified.csv')
    wraps = export('WrapCasesExport','wrap-cases-verified.csv') if combined else []
    gap = export('Return60Export','return60-verified.csv') if combined else []
    sample = old+rows+wraps+gap
    out,pairs = measure(sample,{r['rule'] for r in wraps})
    if (len({r['rule'] for r in sample})!=(184 if combined else 181) or
            out!={(0,0):101+len(gap),(1,0):69,(0,1):9,(0,2):1,(1,1):1+len(wraps)} or
            len(pairs)!=11+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                               for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print('Wrap, simultaneous changes:',sorted(out.items()))


def reference(checkout):
    if checkout:
        # For NEW the regular comparison already covers offsets −1 through 52.
        decider(checkout,f"""
test('{OLD}',46,(1,1),[(12275+i,i>=5) for i in range(-1,53)],(1,-1))
""")


def audit(pilot,fresh,atlas,checkout,combined):
    for f,s in gen.files(pilot):
        if f.read_text()!=s:
            raise ValueError('Regeneration differs at '+str(f))
    module = 'Short30' if combined else 'Short30.Flexible'
    modules = ['Short30.Pilot','Short30.Half'] if pilot else [module,'Short30.Rigid']
    run(HERE,'lake','build',*modules,'Short62.Emit')
    rows = export('Short30PilotExport' if pilot else 'Short30Export','short30-verified.csv',
                  11 if pilot else None)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    contrast()
    names = ['pilot','extend_half','reading_at','checkHalf_sound','contents','missed']
    names += ['Period46.'+name for name in ('aligned','previous','clocks','disagreement',
                                             'no_future_test','old_hull','new_hull','hidden','unread')]
    names += [r['rule']+'.proved' for r in rows]
    examples = """
open AtlasFrontier.Short30 AtlasFrontier.LastFailure
example : Period46.passes Period46.old.word 12280 ∧ ¬ Period46.passes Period46.new.word 54894 :=
  (Period46.disagreement 5).mpr (by decide)
example : ¬ Period46.passes Period46.new.word 54939 :=
  ((Period46.disagreement 50).mpr (by decide)).2
"""
    if not pilot:
        geometry(rows,combined)
        names += ['roster','pilot_count','census','combined','longest','at_four','at_962',
                  'exceptional','counted','decomposition']
        rigid = export('Rigid30Export','rigid30-verified.csv')
        validate(rigid,atlas=atlas,roster=[gen.rigid_input()])
        names += [rigid[0]['rule']+'.'+s for s in ('proved','rigid','no_alternative','clocks')]
        rows += rigid
        if combined:
            names += ['extended','balance','interior','joint_wrap_iff']
        examples += """
example : ¬ ∃ q v, Good LLRRRLRRRLRLLLL.band.word 81289 q v :=
  fun h => (by decide : ¬ (81290 ≤ 81289)) ((longest _).mp h)
example : ¬ ∃ q v, Good LLLLLRLRRLLRLLR.band.word 244645 q v :=
  fun h => (by decide : ¬ (244646 ≤ 244645)) ((LLLLLRLRRLLRLLR.clocks _).2.2.2.2.mp h)
"""
    check_axioms(HERE,modules,['AtlasFrontier.Short30.'+n for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,checkout)
    reference(checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'failed starts from onset')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial 11 and the paired example')
    group.add_argument('--combined',action='store_true',help='include the 184-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
