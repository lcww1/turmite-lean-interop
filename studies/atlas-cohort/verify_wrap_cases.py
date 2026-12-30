"""Audit the two blank joint-wrap proofs and the conditional gain-only result."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess

import generate_wrap_cases as gen
from verify_frontier import HERE, check_axioms, run
from verify_short62 import validate, compare
from verify_wrap import direct
from verify_gaps import decider


def check_gain(row, atlas, checkout):
    """Independent numerical checks only. These cannot prove Arrival."""
    w,t,p,u,v = gen.GAIN,80_669_075,204,-2,2
    if ([row[k] for k in ('rule','T','p','dx','dy','replay','failures')] !=
            [w,str(t),str(p),str(u),str(v),str(t+p),f'{t}-{t+47}']):
        raise ValueError('Wrong pure-gain proposal')
    if atlas:
        # The common validator above checks the hash of the whole file.
        with atlas.open() as f:
            record = next(r for r in csv.DictReader(f) if r['rule']==w)
        if [int(record[k]) for k in ('full_onset','least_period','dx','dy')]!=[t,p,u,v]:
            raise ValueError('Wrong pure-gain Atlas entry')
    if checkout:
        tests = [(s,s>=t+48) for s in [t-1,t,t+47,t+48,t+49,t+48+p]]
        decider(checkout,f'test({w!r},{p},({u},{v}),{tests!r},(1,-1))\n')


def audit(first=False, fresh=False, atlas=None, checkout=None):
    words = list(gen.STOPS)[:1 if first else 2]
    for path,source in gen.files(words[0] if first else None):
        if source!=path.read_text():
            raise ValueError('Regeneration differs at '+str(path))
    with (HERE/'next-30.csv').open() as f:
        selected = list(csv.DictReader(f))[-3:]
    if [r['rule'] for r in selected]!=[*gen.STOPS,gen.GAIN]:
        raise ValueError('Incorrect wrap roster')
    module = 'WrapCases.First' if first else 'WrapCases'
    run(HERE,'lake','build',module,'Short62.Emit')
    script = (HERE/'WrapCasesExport.lean').read_text()
    if first:
        script = script.replace('import WrapCases','import WrapCases.First').replace(
            'AtlasFrontier.WrapCases.both','[AtlasFrontier.WrapCases.LLRRLLLRLRR.result]')
    raw = run(HERE,'lake','env','lean','--stdin','--run',input=script,
              stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(raw)))
    plan = [dict(r,minimum=1,permanent_delay=h,box_runs=b,run_bound=c)
            for r,h,b,c in zip(selected,[0,59],[3,7],[5,9])]
    validate(rows,atlas=atlas,roster=plan[:len(words)])
    for r in selected[:1 if first else 3]:
        direct(r)
    names = ['WrapCases.'+n for n in ['decode_dense','dense','crossing','Crossing.boundary']]
    for w in words:
        names += ['WrapLong.'+w+'.replay']
        names += ['WrapCases.'+w+'.'+n for n in ['verified','rectangle','wrap']]
    if not first:
        if raw!=(HERE/'wrap-cases-verified.csv').read_text():
            raise ValueError('Saved joint-wrap export differs from Lean')
        names.extend(['WrapCases.census','WrapCases.slide_equal','WrapCases.wrap_test'])
        names += ['LastFailure.LLRRLLR.'+n for n in
                  ['arrival_iff','evidence','classified','spectrum','rectangle','wrap']]
    check_axioms(HERE,[module],['AtlasFrontier.'+n for n in names])
    if fresh:
        # A fresh replay already checks every imported prefix block.
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',module)
    compare(rows,checkout)
    if not first:
        check_gain(selected[-1],atlas,checkout)
    print('One joint wrap from blank' if first else
          'Two joint wraps from blank and one pure gain under the stated entry')
    return raw


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first',action='store_true',help='only the 547,595-move proof')
    p.add_argument('--fresh',action='store_true',help='kernel replay including all prefix blocks')
    p.add_argument('--atlas',type=Path,help='pinned highways.csv')
    p.add_argument('--decider',type=Path,help='local turmite-autoresearch checkout')
    args = p.parse_args()
    audit(args.first,args.fresh,args.atlas,args.decider)
