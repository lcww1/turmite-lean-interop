"""Verify 10 then 25 flexible paths, one rigid path, and optionally both joint wraps."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess

import generate_short25 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short38 import measure
from verify_short62 import validate, compare

PAIR = 'LLRRRLLRLLLLR'


def export(script, reference, pilot=False):
    raw = run(HERE,'lake','env','lean','--run',script+'.lean',stdout=subprocess.PIPE).stdout
    saved = (HERE/reference).read_text()
    if pilot:
        saved = ''.join(saved.splitlines(keepends=True)[:11])
    if raw != saved:
        raise ValueError('Export differs from '+reference)
    return list(csv.DictReader(StringIO(raw)))


def geometry(rows, combined):
    out,pairs = measure(rows)
    if (out!={(0,0):16,(1,0):8,(0,1):1} or pairs!={PAIR:[4]}):
        raise ValueError('Unexpected paired slide')
    old = []
    for n in ('62','38','26'):
        with (HERE/f'short{n}-verified.csv').open() as f:
            old.extend(csv.DictReader(f))
    joint = export('WrapCasesExport','wrap-cases-verified.csv') if combined else []
    out,pairs = measure(old+rows+joint,{r['rule'] for r in joint})
    if (len({r['rule'] for r in old+rows+joint})!=151+len(joint) or
            out!={(0,0):86,(1,0):56,(0,1):7,(0,2):1,(1,1):1+len(joint)} or
            len(pairs)!=9+len(joint) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                            for r in joint)):
        raise ValueError('Unexpected number of changing edges')
    print('Wrap, simultaneous changes:',sorted(out.items()))


def audit(pilot, fresh, atlas, decider, combined):
    module = 'Short25' if combined else 'Short25.Flexible'
    modules = ['Short25.Pilot'] if pilot else [module,'Short25.Rigid']
    for f,s in gen.files(pilot):
        if f.read_text()!=s:
            raise ValueError('Regeneration differs at '+str(f))
    run(HERE,'lake','build',*modules,'Short62.Emit')
    rows = export('Short25PilotExport' if pilot else 'Short25Export','short25-verified.csv',pilot)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    examples = ''
    if not pilot:
        geometry(rows,combined)
        names.extend(['roster','pilot_count','census','combined','whole_period','longest','pair_at_four','slide',
                      'exceptional','grows','single','no_pair','counted','decomposition'])
        rigid = export('Rigid25Export','rigid25-verified.csv')
        validate(rigid,atlas=atlas,roster=[gen.rigid_input()])
        names.extend(rigid[0]['rule']+'.'+name for name in
                     ('proved','rigid','no_alternative','clocks'))
        if combined:
            names.extend(['extended','balance','interior','joint_wrap_iff'])
        examples = """
open AtlasFrontier.Short25 AtlasFrontier.LastFailure
example : ¬ ∃ q v, Good LRLRLRRLRRRLRRR.band.word 30713 q v :=
  fun h => (by decide : ¬ (30714 ≤ 30713)) ((longest _).mp h)
example : ¬ ∃ q v, Good LLLLRLLLRRLRRLLR.band.word 68552 q v :=
  fun h => (by decide : ¬ (68553 ≤ 68552)) ((LLLLRLLLRRLRRLLR.clocks _).2.2.2.2.mp h)
"""
        rows += rigid
    check_axioms(HERE,modules,['AtlasFrontier.Short25.'+n for n in names],examples)
    if fresh:
        # In fresh mode LeanChecker accepts exactly one root module.
        for root in modules:
            run(HERE,'lake','env','leanchecker','--fresh','--verbose',root)
    compare(rows,decider)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'failed starts from onset')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial 10')
    group.add_argument('--combined',action='store_true',help='also audit the 153-case sample')
    parser.add_argument('--fresh',action='store_true',help='also run the independent kernel checker')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
