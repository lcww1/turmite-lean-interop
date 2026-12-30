"""Audit seven or sixteen new flexible paths, the gap, and a separate rigid path."""
import argparse
from pathlib import Path

import generate_short16 as gen
from verify_frontier import HERE, check_axioms, run
from verify_gaps import decider
from verify_short30 import export, records
from verify_short38 import measure
from verify_short62 import validate, compare

LEFT = 'LLRRLRLRRLLL'
RIGHT = 'LLRRLRLRRLLR'


def contrast():
    """Check two periods independently, using complex positions and headings."""
    def replay(word,t,drift):
        z,d = 0j,1j
        tape, out, boards = {}, [], []
        for j in range(t+92):
            a = tape.get(z,0)
            if j >= t-1:
                out.append((z,d,a))
            if j in (t+5,t+51):
                boards.append(tape.copy())
            tape[z] = (a+1)%len(word)
            d *= 1j if word[a]=='L' else -1j
            z += d
        used = {e[0] for e in out[6:6+46]}
        x,y = [p.real for p in used],[p.imag for p in used]
        hull = tuple(map(int,(min(x),min(y),max(x),max(y))))
        l,b,r,h = hull
        box = {complex(i,j) for i in range(l,r+1) for j in range(b,h+1)}
        before,after = boards
        bad = {p for p in box if before.get(p,0)!=after.get(p+drift,0)}
        if len(used)!=22 or used & bad:
            raise ValueError('Invalid period-46 footprint')
        return out,hull,bad
    a,h,k = replay(LEFT,122477,1+1j)
    b,j,m = replay(RIGHT,54889,-1-1j)
    if (a[0][2],b[0][2])!=(6,7) or any(
            (4+18j-z,-d,x)!=q or x>=11 for (z,d,x),q in zip(a[1:],b[1:])):
        raise ValueError('Misaligned readings')
    if h!=(19,29,24,33) or j!=(-20,-15,-15,-11) or k or m!={-16-11j,-15-11j}:
        raise ValueError('Unexpected conflicts')


def geometry(rows,pilot,combined):
    out,pairs = measure(rows)
    expected = {'LLRRRLLRLLLRL':[4],'LLRRLLRRRLLLLRL':[12,224]}
    if not pilot:
        expected[LEFT] = [33]
    if pairs!=expected or out!=({(0,0):3,(1,0):2,(0,1):1,(0,2):1} if pilot else
                                {(0,0):6,(1,0):7,(0,1):2,(0,2):1}):
        raise ValueError('Incorrect paired slides')
    if pilot:
        return
    old = []
    for n in (62,38,26,25,30):
        old += records(f'short{n}-verified.csv')
    wraps = export('WrapCasesExport','wrap-cases-verified.csv') if combined else []
    target = export('Return60Export','return60-verified.csv') if combined else []
    sample = old+rows+wraps+target
    out,pairs = measure(sample,{r['rule'] for r in wraps})
    if (len({r['rule'] for r in sample})!=(200 if combined else 197) or
            out!={(0,0):107+len(target),(1,0):76,(0,1):11,(0,2):2,(1,1):1+len(wraps)} or
            len(pairs)!=14+len(wraps) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                              for r in wraps)):
        raise ValueError('Incorrect cumulative slide counts')
    print('Wrap, simultaneous changes:',sorted(out.items()))


def external(rows,checkout,pilot):
    if not checkout:
        return
    compare([r for r in rows if r['rule']!=gen.GAP],checkout)
    decider(checkout,"""
test('LLRRRLRLRRLLLR',726,(-5,-5),[(101300+i,27<=i<201 or i>=713) for i in [*range(-1,715),1439]],(1,-1))
""")
    if not pilot:
        # Compare aligned offsets −1 through 52. LEFT already has −1 through
        # 6 and 51 in the standard tests, so do not count them twice.
        decider(checkout,f"""
test('{LEFT}',46,(1,1),[(122477+i,i>=5) for i in range(7,53) if i!=51],(1,-1))
test('{RIGHT}',46,(-1,-1),[(54889+i,i>=51) for i in range(-1,53)],(1,-1))
""")


def audit(pilot,fresh,atlas,checkout,combined):
    for f,s in gen.files(pilot):
        if f.read_text()!=s:
            raise ValueError('Regeneration differs at '+str(f))
    module = 'Short16' if combined else 'Short16.Flexible'
    modules = ['Short16.Pilot'] if pilot else [module,'Short16.Rigid']
    if combined:
        # WrapCasesExport and Return60Export import this earlier emitter.
        modules.append('Short62.Emit')
    run(HERE,'lake','build',*modules,'Short16.Emit')
    rows = export('Short16PilotExport' if pilot else 'Short16Export','short16-verified.csv',
                  7 if pilot else None)
    roster = gen.inputs(pilot)
    # The older validator labels the exported first delay "permanent_delay".
    # For this one record the first and permanent starts differ.
    if (roster[2]['first_delay'],roster[2]['permanent_delay'])!=(27,713):
        raise ValueError('Incorrect gap boundaries')
    roster[2] = dict(roster[2],permanent_delay=roster[2]['first_delay'])
    validate(rows,atlas=atlas,roster=roster)
    geometry(rows,pilot,combined)
    names = ['pilot','Entry.clocks','Entry.windows','Entry.accounting']
    names += [r['rule']+'.proved' for r in rows if r['rule']!=gen.GAP]
    names += [gen.GAP+'.'+name for name in ('walk','observations','boundary','conflicts',
        'positive','moves','primitive','alternative','classified','clocks','lower','any_rectangle',
        'exact_schedule','passing')]
    examples = """
open AtlasFrontier.Short16 AtlasFrontier.LastFailure
example : ∃ q v, Good LLRRRLRLRRLLLR.band.word 101327 q v :=
  (LLRRRLRLRRLLLR.passing _).mpr (by decide)
example : ¬ ∃ q v, Good LLRRRLRLRRLLLR.band.word 101501 q v :=
  fun h => (by decide : ¬ (101501 < 101501 ∨ 102013 ≤ 101501)) ((LLRRRLRLRRLLLR.passing _).mp h).2
example : ∃ q v, Good LLRRRLRLRRLLLR.band.word 102013 q v :=
  (LLRRRLRLRRLLLR.passing _).mpr (by decide)
"""
    if not pilot:
        contrast()
        names += ['roster','census','combined','longest','at4','at12','at224','at33','two',
                  'split','paired_words','exceptions','counted','decomposition','included',
                  'distinct','Included.passes']
        names += ['Period46.'+s for s in ('words','aligned','translated','unseen','previous',
            'hull','clean','conflict_pair','clocks','disagreement','no_future_test')]
        rigid = export('Rigid16Export','rigid16-verified.csv')
        validate(rigid,atlas=atlas,roster=[gen.rigid_input()])
        names += [rigid[0]['rule']+'.'+s for s in ('proved','rigid','no_alternative','clocks')]
        rows += rigid
        if combined:
            names += ['extended','balance','interior','joint_wrap_iff','passing','only_gap','gap_in_sample']
        examples += """
example : ¬ ∃ q v, Good LLLLLRRRRRLLL.band.word 103046 q v :=
  fun h => (by decide : ¬ (103047 ≤ 103046)) ((longest _).mp h)
example : ¬ ∃ q v, Good LRRLRLRLLLRLRLR.band.word 817762 q v :=
  fun h => (by decide : ¬ (817763 ≤ 817762)) ((LRRLRLRLLLRLRLR.clocks _).2.2.2.2.mp h)
example : AtlasFrontier.Short30.Period46.passes Period46.left.word 122482 ∧
    ¬ AtlasFrontier.Short30.Period46.passes Period46.right.word 54894 :=
  (Period46.disagreement 5).mpr (by decide)
"""
    check_axioms(HERE,modules,['AtlasFrontier.Short16.'+n for n in names],examples)
    if fresh:
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    external(rows,checkout,pilot)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'moves to first passes')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial seven')
    group.add_argument('--combined',action='store_true',help='include the 200-case census')
    parser.add_argument('--fresh',action='store_true',help='also replay all imported dependencies')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
