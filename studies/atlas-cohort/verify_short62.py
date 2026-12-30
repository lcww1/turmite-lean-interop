"""Reproduce the pilot or the full short cohort, with optional external checks."""
import argparse
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import subprocess

import generate_short62 as gen
from verify_frontier import HERE, SURVEY, check_axioms, run
from verify_gaps import ATLAS, decider


def validate(rows, pilot=False, atlas=None, roster=None):
    with SURVEY.open() as f:
        survey = {r['rule']:r for r in csv.DictReader(f)}
    catalog = {}
    if atlas:
        if sha256(atlas.read_bytes()).hexdigest()!=ATLAS:
            raise ValueError('Expected Atlas 538579e data/highways.csv')
        with atlas.open() as f:
            catalog = {r['rule']:r for r in csv.DictReader(f)}
    expected = (13 if pilot else 62) if roster is None else len(roster)
    plan = gen.inputs()[:expected] if roster is None else roster
    if (len(rows)!=expected or
            [r['rule'] for r in rows]!=[r['rule'] for r in plan] or
            len(set(r['rule'] for r in rows))!=len(rows)):
        raise ValueError('Incorrect sample')
    for r,s in zip(rows,plan):
        w = r['rule']
        if (any(r[k]!=v for k,v in survey[w].items()) or any(r[k]!=str(s[v]) for k,v in
                zip('clock period dx dy min_visits delay box_runs run_bound'.split(),
                    'T p dx dy minimum permanent_delay box_runs run_bound'.split()))):
            raise ValueError('Mismatched row '+w)
        if atlas and any(r[k]!=catalog[w][v] for k,v in
                         zip('position pose clock period dx dy'.split(),
                             'path_onset pose_onset full_onset least_period dx dy'.split())):
            raise ValueError('Mismatched Atlas record '+w)
        t,p,u,v,h = (int(r[k]) for k in ('clock','period','dx','dy','delay'))
        if int(r['rectangle'])!=t+h or int(s['replay'])!=t+p:
            raise ValueError('Clock error '+w)
        # Independent unit-step replay, north first, using complex coordinates.
        head,forward,delta = 0,1j,complex(u,v)
        tape,path = {},[]
        for _ in range(t+2*p+1):
            a = tape.get(head,0)
            path.append((head,forward,a))
            forward *= 1j if w[a]=='L' else -1j
            tape[head] = (a+1)%len(w)
            head += forward
        def boundary(n):
            return 1+max(i for i,(z,d,a) in enumerate(path[:-p])
                         if (z+delta,d,a)[:n]!=path[i+p][:n])
        if [boundary(i) for i in (1,2,3)]!=[int(r[k]) for k in ('position','pose','clock')]:
            raise ValueError('Failed clock boundary '+w)
        if r['outcome']=='rigid':
            # This export has no alternate phase or predecessor diagnostics.
            if r['alternative'] or any((w+w)[j:j+int(r['min_visits'])]==w[:int(r['min_visits'])]
                                       for j in range(1,len(w))):
                raise ValueError('Unexpected matching rotation '+w)
            continue
        z,d = path[t-1][0],path[t][1]
        xs,ys = zip(*[(e.real,e.imag) for e,_,_ in path[t:t+p]])
        inside = min(xs)<=z.real<=max(xs) and min(ys)<=z.imag<=max(ys)
        if (r['heading']!={1j:'N',1:'E',-1j:'S',-1:'W'}[d] or
                r['contains_previous']!=str(inside).lower() or
                [z.real,z.imag,(delta/d).real,min(xs),min(ys),max(xs)-min(xs)+1,max(ys)-min(ys)+1]!=
                [int(r[k]) for k in 'previous_x previous_y along west south width height'.split()]):
            raise ValueError('Incorrect first hull '+w)


def audit(pilot, fresh, atlas, checkout):
    module = 'Short62.Pilot' if pilot else 'Short62'
    for file,code in gen.files(pilot):
        if file.read_text()!=code:
            raise ValueError('Regeneration differs at '+str(file))
    run(HERE,'lake','build',module,'Short62.Emit')
    script = 'Short62PilotExport.lean' if pilot else 'Short62Export.lean'
    raw = run(HERE,'lake','env','lean','--run',script,stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(raw)))
    validate(rows,pilot,atlas)
    if not pilot:
        saved = (HERE/'short62-verified.csv').read_text()
        html = (HERE/'short62.html').read_text()
        if saved!=raw or html.count('id="records">\n'+saved+'</script>')!=1:
            raise ValueError('Saved proof export or explorer differs from Lean')
    names = ['pilot','paired_sound','Boundary.onsets','final_interval','alt_sound','certify',
             'Proved.positions','Proved.poses','Proved.turns','Proved.observations','Proved.rectangle',
             'Proved.any_rectangle','Record.unique','Record.exact','Record.exterior','Record.necessary']
    names.extend(r['rule']+'.proved' for r in rows)
    generic = ['profile_steps','predecessor_position','predecessor_conflict','outside','forward',
               'exterior_bound','immediate_bound']
    examples = """
open AtlasFrontier.Short62 AtlasFrontier.LastFailure
example : stepAt 50 51 ⟨0,1,2⟩ = true := by decide +kernel
example : stepAt 50 50 ⟨0,1,2⟩ = false := by decide +kernel
example : stepAt 50 52 ⟨1,50,1⟩ = false := by decide +kernel
example : ¬ ∃ q v, Good LLLLRLRRLLR.band.word 309 q v :=
  fun h => (by decide : ¬ (310 ≤ 309)) ((LLLLRLRRLLR.proved.any_rectangle _).mp h)
"""
    if not pilot:
        names.extend(['visits','delays','obstruction','separate','census','longest','two_long',
                      'Record.prior_conflict','Record.other_conflict'])
        generic.extend(['sweep_behind','another'])
    check_axioms(HERE,[module],['AtlasFrontier.Short62.'+n for n in names]+
                 ['AtlasFrontier.LastFailure.'+n for n in generic],examples)
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose',module)
    compare(rows,checkout)
    print(len(rows),'blank proofs,',sum(int(r['delay']) for r in rows),'failed starts from onset')
    return raw


def compare(rows,checkout):
    if checkout:
        # Run the original code in isolation, without loading the rest of the checkout.
        tests = [(r['rule'],*(int(r[k]) for k in ('period','dx','dy','clock','rectangle')))
                 for r in rows]
        decider(checkout,f"""
for w,p,x,y,t,s in {tests!r}:
    times = [*range(t-1,s+2),s+p]
    test(w,p,(x,y),[(i,s<=i) for i in times],(1,-1))
""")


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pilot',action='store_true',help='only the initial 13 entries')
    p.add_argument('--fresh',action='store_true',help='also run the independent kernel checker')
    p.add_argument('--atlas',type=Path,help='pinned highways.csv')
    p.add_argument('--decider',type=Path,help='local turmite-autoresearch checkout')
    p.add_argument('--output',type=Path,help='new CSV for the proof export')
    args = p.parse_args()
    raw = audit(args.pilot,args.fresh,args.atlas,args.decider)
    if args.output:
        with args.output.open('x') as f:
            f.write(raw)
