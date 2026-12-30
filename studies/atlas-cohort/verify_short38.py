"""Replay the first 22 or all 38 and audit the cumulative 100-case result."""
import argparse
import csv
from collections import Counter
from io import StringIO
from pathlib import Path
import subprocess

import generate_short38 as gen
from verify_frontier import HERE, check_axioms, run
from verify_short62 import validate, compare


def measure(rows, joint_wraps=()):
    # Independent sliding windows with complex coordinates. Include the transition
    # from phase p-1 to phase p, which linear run counts do not see.
    out = Counter()
    pairs = {}
    for r in rows:
        w = r['rule']
        t,p = int(r['clock']),int(r['period'])
        head,forward = 0j,1j
        tape,path = {},[]
        for i in range(t+2*p):
            if i>=t:
                path.append(head)
            a = tape.get(head,0)
            forward *= 1j if w[a]=='L' else -1j
            tape[head] = (a+1)%len(w)
            head += forward
        def inside(z,x,y):
            return min(x)<=z.real<=max(x) and min(y)<=z.imag<=max(y)
        def box(x,y):
            return min(x),min(y),max(x),max(y)
        x = Counter(z.real for z in path[:p])
        y = Counter(z.imag for z in path[:p])
        steps,changed = [],0
        for i in range(p):
            old,new = path[i],path[i+p]
            before = box(x,y)
            gained = not inside(new,x,y)
            for c,a,b in [(x,old.real,new.real),(y,old.imag,new.imag)]:
                c[b] += 1
                c[a] -= 1
                if not c[a]:
                    del c[a]
            lost = not inside(old,x,y)
            after = box(x,y)
            if sum(abs(a-b) for a,b in zip(before,after))!=gained+lost:
                raise ValueError('Unexpected edge movement '+w)
            if gained and lost:
                steps.append(i)
            wrap = before!=after
            changed += wrap
        if ((r['contains_previous']=='true')==wrap or (p-1 in steps)!=(w in joint_wraps) or
                1+changed-wrap!=int(r['box_runs']) or
                1+changed+len(steps)!=int(r['run_bound'])):
            raise ValueError('Unexpected deficit '+w)
        if steps:
            pairs[w] = steps
        out[int(wrap),len(steps)] += 1
    return out,pairs


def geometry(rows):
    out,pairs = measure(rows)
    if (out!={(0,0):52,(1,0):40,(0,1):6,(0,2):1,(1,1):1} or
            pairs['LLLRRRLLLLRRLLRL']!=[4,362] or pairs['LLRRLRLRRLL']!=[32]):
        raise ValueError('Unexpected joint steps')
    print('Wrap, simultaneous steps:',sorted(out.items()))


def audit(pilot, fresh, atlas, checkout):
    module = 'Short38.Pilot' if pilot else 'Short38'
    for file,code in gen.files(pilot):
        if file.read_text()!=code:
            raise ValueError('Regeneration differs at '+str(file))
    run(HERE,'lake','build',module,'Short62.Emit')
    script = 'Short38PilotExport.lean' if pilot else 'Short38Export.lean'
    raw = run(HERE,'lake','env','lean','--run',script,stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(raw)))
    validate(rows,atlas=atlas,roster=gen.inputs(pilot))
    names = ['pilot','pilot_loss']+[r['rule']+'.proved' for r in rows]
    more = []
    if not pilot:
        if (HERE/'short38-verified.csv').read_text()!=raw:
            raise ValueError('Saved proof export differs from Lean')
        with (HERE/'short62-verified.csv').open() as f:
            geometry(list(csv.DictReader(f))+rows)
        names.extend(['census','combined','longest','exceptions','wraps','deficits',
                      'mixed','breakdown','interior','Windows.balance','windows',
                      'routine','remaining','locate','at4','at362','at32','joinChecks'])
        more = ['AtlasFrontier.LastFailure.Edges.accounting']
    check_axioms(HERE,[module],['AtlasFrontier.Short38.'+n for n in names]+more,'')
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',module)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'failed starts from onset')
    return raw


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pilot',action='store_true',help='only the initial 22 entries')
    p.add_argument('--fresh',action='store_true',help='also run the independent kernel checker')
    p.add_argument('--atlas',type=Path,help='pinned highways.csv')
    p.add_argument('--decider',type=Path,help='local turmite-autoresearch checkout')
    p.add_argument('--output',type=Path,help='new CSV for the proof export')
    args = p.parse_args()
    raw = audit(args.pilot,args.fresh,args.atlas,args.decider)
    if args.output:
        with args.output.open('x') as f:
            f.write(raw)
