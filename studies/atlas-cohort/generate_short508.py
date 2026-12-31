"""Propose the next 25 primitive paths, in the order of the fixed roster."""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

from generate_short62 import batch, candidate
from generate_short38 import partition
from generate_short350 import proof_snapshots
from plan_short import inspect

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short508'


def roster(pilot=False):
    with (HERE/'next-508349.csv').open() as stream:
        rows = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if len(rows)!=(15 if pilot else 25):
        raise ValueError('Unexpected roster')
    return rows


@lru_cache(maxsize=2)
def inputs(pilot=False):
    return [inspect(r) for r in roster(pilot)]


def single(r):
    text,face = candidate(r,'Short508')
    source = partition(text,r,threshold=1400,width=2)
    source = proof_snapshots(source,r['T'])
    return source.replace('(joinChecks ', '(AtlasFrontier.Short38.joinChecks '),face


def files(pilot=False):
    rows = inputs(pilot)
    cuts = [0,3,6,9,12,15] + ([] if pilot else [18,21,23,25])
    for j,(i,stop) in enumerate(zip(cuts,cuts[1:]),1):
        group = []
        for r in rows[i:stop]:
            text,face = single(r)
            group.append((r,face))
            yield TARGET/(r['rule']+'.lean'),text
        yield TARGET/f'Batch{j}.lean',batch(group,j,'Short508')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    args = parser.parse_args()
    TARGET.mkdir(exist_ok=True)
    for dest,text in files(args.pilot):
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
