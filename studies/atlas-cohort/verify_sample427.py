"""Audit the 427 combined proofs, the nine forecasts and all 84 peak starts."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess
from math import gcd
from verify_frontier import HERE, check_axioms, run
from verify_short30 import records
from scan_spatial427 import sample
from verify_sample403 import compare


def check(rows):
    if rows!=sample():
        raise ValueError('Mismatch between the aggregate Lean export and the individual receipts')
    if [(r['rule'],r['period']) for r in rows]!=[
            (r['rule'],r['period']) for r in records('spatial427.csv')]:
        raise ValueError('Spatial roster')
    proposal = [r for r in records('next-3500000.csv') if r['group']!='rigid']
    if len(proposal)!=7:
        raise ValueError('Expected seven')
    for planned,actual in zip(proposal,rows[418:425]):
        t,p = int(actual['clock']),int(actual['period'])
        if (planned['group']!=('first' if t+p<=3250000 else 'next') or
            [planned[k] for k in ('rule','T','p','dx','dy')]!=
            [actual[k] for k in ('rule','clock','period','dx','dy')] or
            int(planned['replay'])!=t+p):
            raise ValueError(actual)
    costs = records('spatial-cost18.csv')
    for planned,actual in zip(costs,rows[425:]):
        if (planned['rule']!=actual['rule'] or planned['period']!=actual['period'] or
            int(planned['replay'])!=int(actual['clock'])+int(actual['period'])):
            raise ValueError(actual)
    if len(costs)!=18 or [(r['rule'],r['period']) for r in costs]!=[
            (r['rule'],r['period']) for r in records('spatial-length18.csv')]:
        raise ValueError('Length roster')


def check_corners(text):
    observed = []
    for r in records('waits-intervals.csv'):
        if r['rule']!='LLRLRRLLLRLRR':
            continue
        if r['shared']!=r['with_waits'] or not r['shared']:
            raise ValueError(r)
        for i in range(int(r['lo']),int(r['stop'])):
            observed.append([str(i),r['interrupted'],r['shared'] if r['count']=='2' else ''])
    if list(csv.reader(StringIO(text)))!=observed or sum(bool(r[-1]) for r in observed)!=84:
        raise ValueError('Changed period-232 overlaps')


def verify_costs(text):
    if text.encode()!=(HERE/'comparison-minima.csv').read_bytes():
        raise ValueError('Cost export')
    minima = list(csv.DictReader(StringIO(text)))
    planned = records('spatial-length18.csv')
    if len(minima)!=18 or len(planned)!=18:
        raise ValueError('Missing minimum')
    for a,b in zip(minima,planned):
        d,p = int(a['span']),int(a['period'])
        def maximal(length):
            ts = [t for t in range(1,d) if d%t==0 and length*t%d==0]
            return [t for t in ts if all(u%t or u==t for u in ts)]
        raw = maximal(0)
        filtered = maximal(p)
        costs = sorted(gcd(d,int(n)) for n in a['offsets'].split())
        if (a['rule']!=b['rule'] or a['period']!=b['period'] or a['span']!=b['span'] or
                a['minimum']!=b['comparisons'] or int(a['minimum'])!=len(filtered) or
                list(map(int,a['unfiltered'].split()))!=raw or len(raw)!=int(b['original']) or
                list(map(int,a['maximal'].split()))!=filtered or costs!=filtered):
            raise ValueError(a)


def audit(reader=None,replay=False):
    names = ('batch aggregate records no_three spatial afterwards interrupted regained '
             'source232 each_start all_interruptions waits two_corners geometry peak_shift '
             'no_fixed positive jump Corners.maximum Corners.sizes all_minima minimal without_length original_minimal')
    check_axioms(HERE,['Sample427'],['AtlasFrontier.Sample427.'+n for n in names.split()]+[
        'AtlasFrontier.LastFailure.Diagonal.'+n for n in ('Tail.pinned','corner_displacement')])
    def export(name):
        return run(HERE,'lake','env','lean','--run',name+'.lean',stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(export('Sample427Export'))))
    check(rows)
    check_corners(export('Sample427Corners'))
    verify_costs(export('Sample427Costs'))
    if reader:
        compare(rows,reader)
    if replay:
        modules = ['TurmiteInterop.ComparisonCost','GapBlank.Peak','Sample427.Minimum','Sample427.Corners','Sample427.Contrast','Sample427.Link','Sample427']
        for name in modules:
            script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
            run(HERE,'lake','env','lean','--stdin',input=script)
            print('Replayed',name,flush=True)
    print('Matched 427 proofs, four plus three short walks, two length tests and 84 peak starts.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reader',type=Path)
    parser.add_argument('--replay',action='store_true',help='also replay the new joins against built imports')
    args = parser.parse_args()
    run(HERE,'lake','build','Sample427')
    audit(args.reader,args.replay)
