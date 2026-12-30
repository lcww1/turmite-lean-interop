"""Propose the next two sets of primitive proofs via the Short62 generator."""
import argparse
import csv
from pathlib import Path

from generate_short62 import batch, candidate
from generate_short38 import partition
from plan_short import inspect

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short26'


def inputs(pilot=False):
    with (HERE/'next-30.csv').open() as stream:
        data = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if len(data)!=(14 if pilot else 26):
        raise ValueError('Unexpected roster')
    return [inspect(r) for r in data]


def rigid_input():
    with (HERE/'next-30.csv').open() as stream:
        row, = (r for r in csv.DictReader(stream) if r['group']=='rigid')
    return inspect(row)


def files(pilot=False):
    rows = inputs(pilot)
    cuts = [0,5,10,14] + ([] if pilot else [18,21,23,26])
    for j,(i,stop) in enumerate(zip(cuts,cuts[1:]),1):
        group = []
        for r in rows[i:stop]:
            w = r['rule']
            text,face = candidate(r,"Short26")
            group.append((r,face))
            yield TARGET/(w+'.lean'), partition(text,r,threshold=2500,width=2).replace('(joinChecks ', '(AtlasFrontier.Short38.joinChecks ')
        yield TARGET/f'Batch{j}.lean', batch(group,j,"Short26")
    if not pilot:
        r = rigid_input()
        text,_ = candidate(r,"Short26",rigid=True)
        yield TARGET/(r['rule']+'.lean'), text


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    args = parser.parse_args()
    TARGET.mkdir(exist_ok=True)
    for dest,text in files(args.pilot):
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
