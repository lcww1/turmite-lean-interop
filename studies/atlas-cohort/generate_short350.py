"""Propose 26 primitive proofs, using piecewise hulls for the longest period."""
import argparse
import csv
import re
from functools import lru_cache
from pathlib import Path

from generate_short62 import batch, candidate
from generate_short38 import partition
import generate_short350_long as long
from plan_short import inspect

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short350'


LONG = long.WORD


def roster(pilot=False):
    with (HERE/'next-27.csv').open() as stream:
        data = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if len(data)!=(13 if pilot else 26):
        raise ValueError('Unexpected roster')
    return data


@lru_cache(maxsize=2)
def inputs(pilot=False):
    return [inspect(r) if r['rule']!=LONG else special(r) for r in roster(pilot)]


def special(r):
    # Avoid the quadratic window scan in plan_short.inspect for this period.
    # The long generator measures this partition and witness independently.
    if [r[k] for k in ('rule','T','p','dx','dy','replay','gaps','failures')]!=[
            LONG,'253715','54280','-32','-32','307995','0','253715-253891']:
        raise ValueError('Changed long-period proposal')
    return dict(rule=LONG,T=253715,p=54280,dx=-32,dy=-32,replay=307995,
                box_runs=129,run_bound=129,minimum=1,permanent_delay=177)


def proof_snapshots(text, clock):
    """Keep kernel reduction but skip native code for proof-only snapshots.

    The exporter needs the observation pose and previous departure.
    Other snapshots are used solely as parameters of Lean theorems.
    """
    def replace(match):
        return ('' if int(match[1]) in (clock-1,clock) else 'noncomputable ') + match[0]
    return re.sub(r'^def at(\d+) : Snapshot',replace,text,flags=re.MULTILINE)


def files(pilot=False, ordinary=False):
    rows = inputs(pilot)
    cuts = [0,3,6,9,13] + ([] if pilot else [16,17,20,23,26])
    for j,(i,stop) in enumerate(zip(cuts,cuts[1:]),1):
        if j==6:
            if rows[i]['rule']!=LONG or stop-i!=1:
                raise ValueError('Changed long candidate')
            if not ordinary:
                yield from long.files()
            continue
        group = []
        for r in rows[i:stop]:
            w = r['rule']
            text,face = candidate(r,"Short350")
            group.append((r,face))
            source = partition(text,r,threshold=1400,width=2)
            if j>4:
                source = proof_snapshots(source,r['T'])
            yield TARGET/(w+'.lean'),source.replace('(joinChecks ', '(AtlasFrontier.Short38.joinChecks ')
        yield TARGET/f'Batch{j}.lean', batch(group,j,"Short350")


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    parser.add_argument('--ordinary',action='store_true')
    args = parser.parse_args()
    TARGET.mkdir(exist_ok=True)
    for dest,text in files(args.pilot,args.ordinary):
        dest.parent.mkdir(exist_ok=True,parents=True)
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
