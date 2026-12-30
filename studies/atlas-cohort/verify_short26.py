"""Audit the first 14, or all 26 and the separate rigid example, from blank."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess

import generate_short26 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short38 import measure
from verify_short62 import validate, compare


def export(script, reference, pilot=False):
    raw = run(HERE,'lake','env','lean','--run',script+'.lean',stdout=subprocess.PIPE).stdout
    saved = (HERE/reference).read_text()
    if pilot:
        saved = ''.join(saved.splitlines(keepends=True)[:15])
    if raw != saved:
        raise ValueError('Export differs from '+reference)
    return list(csv.DictReader(StringIO(raw)))


def audit(pilot, fresh, atlas, decider, combined):
    modules = ['Short26.Pilot'] if pilot else ['Short26','Short26.Rigid']
    if combined:
        modules.append('Sample128')
    for f,s in gen.files(pilot):
        if f.read_text()!=s:
            raise ValueError('Regeneration differs at '+str(f))
    run(HERE,'lake','build',*modules,'Short62.Emit')
    rows = export('Short26PilotExport' if pilot else 'Short26Export','short26-verified.csv',pilot)
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    names = ['pilot']+[r['rule']+'.proved' for r in rows]
    extra = []
    if not pilot:
        names.extend(['roster','pilot_count','census','combined','longest','sharp','decomposition',
                      'rigid_from_rays','certifyRigid','RigidProof.clock'])
        rigid = export('RigidShortExport','rigid-short-verified.csv')
        validate(rigid,atlas=atlas,roster=[gen.rigid_input()])
        names.extend(rigid[0]['rule']+'.'+name for name in
                     ('proved','rigid','no_alternative','clocks'))
        old = []
        for n in ('62','38'):
            with (HERE/f'short{n}-verified.csv').open() as f:
                old.extend(csv.DictReader(f))
        joint = export('WrapCasesExport','wrap-cases-verified.csv') if combined else []
        out,pairs = measure(old+rows+joint,{r['rule'] for r in joint})
        if (out!={(0,0):70,(1,0):48,(0,1):6,(0,2):1,(1,1):1+len(joint)} or
                len(pairs)!=8+len(joint) or any(pairs.get(r['rule'])!=[int(r['period'])-1]
                                                for r in joint)):
            raise ValueError('Unexpected change of edges')
        if combined:
            extra = ['AtlasFrontier.Sample128.'+n for n in
                     ('census','balance','interior','joint_wrap_iff')]
        print('Wrap, simultaneous changes:',sorted(out.items()))
        rows += rigid
    check_axioms(HERE,modules,['AtlasFrontier.Short26.'+n for n in names]+extra)
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',*modules)
    compare(rows,decider)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'failed starts from onset')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pilot',action='store_true',help='only the initial 14')
    group.add_argument('--combined',action='store_true',help='also audit the 128-case sample')
    parser.add_argument('--fresh',action='store_true',help='also run the independent kernel checker')
    parser.add_argument('--atlas',type=Path,help='pinned highways.csv')
    parser.add_argument('--decider',type=Path,help='local archived turmite-autoresearch checkout')
    args = parser.parse_args()
    audit(args.pilot,args.fresh,args.atlas,args.decider,args.combined)
