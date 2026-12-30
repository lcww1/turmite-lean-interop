"""Propose the next two sets of primitive proofs via the Short62 generator."""
import argparse
import csv
from pathlib import Path

from generate_short62 import batch, candidate
from plan_short import inspect

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short38'


def inputs(pilot=False):
    with (HERE/'next-43.csv').open() as stream:
        data = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if len(data)!=(22 if pilot else 38):
        raise ValueError('Unexpected roster')
    return [inspect(r) for r in data]


def partition(text,row,*,threshold=4000,width=4):
    """Bound the reduction cache for the longest two periods.

    The optional list of departures is fully checked against the replay.
    The assembled path and profile tests have precisely the old types.
    """
    t,p = row['T'],row['p']
    if p<threshold:
        return text
    from generate_profiles import run
    cells = run(row['rule'],t,p)[0]
    text = text.replace('import Short62.Proof','import Short38.Join')
    before,rest = text.split('def plan : List Profile := [\n  ')
    raw,rest = rest.split(']\n\n',1)
    profiles = raw.split(',\n  ')
    definitions = []
    checks = []
    def split(name,kind,terms,width,test):
        blocks = []
        proofs = []
        for j,i in enumerate(range(0,len(terms),width)):
            sub = name+str(j)
            blocks.append(sub)
            separator = ',\n  ' if kind=='Profile' else ','
            definitions.append(f'def {sub} : List {kind} := [' + separator.join(terms[i:i+width])+']')
            checks.append(f'theorem test{sub} : {sub}.all {test} = true := by decide +kernel')
            proofs.append('test'+sub)
        joined,proof = blocks[-1],proofs[-1]
        for sub,hyp in reversed(list(zip(blocks[:-1],proofs[:-1]))):
            joined,proof = f'({sub} ++ {joined})',f'(joinChecks {hyp} {proof})'
        definitions.append(f'def {name} : List {kind} := {joined}')
        checks.append(f'theorem test{name} : {name}.all {test} = true :=\n  {proof}')
    split('path','Cell',[str(z).replace(' ','') for z in cells],128,
          '(fun x => decide (broad.Inside x ∧ height sites (single x) band.drift = 0))')
    split('plan','Profile',profiles,width,
          f'(fun g => g.check broad {p} (path ++ path.map (shift band.drift 1)))')
    rest = rest.replace(f'def path := (trace band grid {p} at{t}).getD []\n\n','')
    a,b = rest.split('theorem proved')
    c,d = b.split('    (by decide +kernel) (by decide +kernel) (by decide +kernel)\n',1)
    checks.append(f'''theorem covered : covers {p} (compile band.drift sites plan) = true := by decide +kernel
theorem found : ((List.range {p}).all fun i =>
    (plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true := by decide +kernel
theorem counted : 1 + changes (panelAt broad plan) ({p}-1) = {row['box_runs']} := by decide +kernel''')
    end = d[d.index('end AtlasFrontier.'):]
    return (before+'\n'.join(definitions)+'\n\n'+a+'\n'.join(checks)+'\n\ntheorem proved'+c+
            '    testpath (by decide +kernel) (by decide +kernel)\n'+
            '    testplan covered (by decide +kernel) found counted\n\n'+end)


def files(pilot=False):
    rows = inputs(pilot)
    cuts = [0,6,12,18,22] + ([] if pilot else [28,34,38])
    for j,(i,stop) in enumerate(zip(cuts,cuts[1:]),1):
        group = []
        for r in rows[i:stop]:
            w = r['rule']
            text,face = candidate(r,"Short38")
            group.append((r,face))
            yield TARGET/(w+'.lean'), partition(text,r)
        yield TARGET/f'Batch{j}.lean', batch(group,j,"Short38")


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    args = parser.parse_args()
    TARGET.mkdir(exist_ok=True)
    for dest,text in files(args.pilot):
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
