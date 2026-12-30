"""Propose the next two sets of primitive proofs via the Short62 generator."""
import argparse
import csv
from pathlib import Path

from generate_short62 import batch, candidate
from generate_short38 import partition
from plan_short import inspect

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short16'


GAP = 'LLRRRLRLRRLLLR'


def describe(row):
    if row['rule']!=GAP:
        return inspect(row)
    if (row['gaps'],row['failures'])!=('1','101300-101326 101501-102012'):
        raise ValueError('Expected the selected period-726 gap')
    # Reuse the geometric checks for this path. Keep the first success and
    # the permanent start distinct. Do not invoke the final-interval theorem.
    data = inspect(dict(row,gaps='0'))
    data['first_delay'] = 27
    return data


def gap_file(text):
    return text[:text.index('theorem proved')]+"""theorem walk : Path band.word 101300 726 path :=
  trace_sound seg101300 (by decide +kernel)

theorem observations : Translation.Events band.word band.drift 726 101300 :=
  events (by decide) (by decide) walk conflicts
    (moved (p := 726) seg101300 seg102026 (by decide +kernel)) (by decide +kernel)

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
"""


def inputs(pilot=False):
    with (HERE/'next-17.csv').open() as stream:
        data = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if data[2]["rule"]!=GAP or len(data)!=(7 if pilot else 16):
        raise ValueError('Unexpected roster')
    return [describe(r) for r in data]


def rigid_input():
    with (HERE/'next-17.csv').open() as stream:
        row, = (r for r in csv.DictReader(stream) if r['group']=='rigid')
    return inspect(row)


def files(pilot=False):
    rows = inputs(pilot)
    cuts = [0,2,7] + ([] if pilot else [10,13,16])
    for j,(i,stop) in enumerate(zip(cuts,cuts[1:]),1):
        group = []
        for r in rows[i:stop]:
            w = r['rule']
            if w==GAP:
                text,_ = candidate(dict(r,permanent_delay=r['first_delay']),"Short16")
                yield TARGET/(w+'.lean'), gap_file(text)
                continue
            text,face = candidate(r,"Short16")
            group.append((r,face))
            yield TARGET/(w+'.lean'), partition(text,r,threshold=2000,width=2).replace('(joinChecks ', '(AtlasFrontier.Short38.joinChecks ')
        yield TARGET/f'Batch{j}.lean', batch(group,j,"Short16")
    if not pilot:
        r = rigid_input()
        text,_ = candidate(r,"Short16",rigid=True)
        text = text.replace(' : RigidProof claim',' : AtlasFrontier.Short26.RigidProof claim')
        text = text.replace('  certifyRigid (','  AtlasFrontier.Short26.certifyRigid (')
        yield TARGET/(r['rule']+'.lean'), text


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    args = parser.parse_args()
    TARGET.mkdir(exist_ok=True)
    for dest,text in files(args.pilot):
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
