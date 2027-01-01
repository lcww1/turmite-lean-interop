"""Check the aggregate against all 437 exported blank proofs."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess
from verify_frontier import HERE, check_axioms, run
from verify_short30 import records
from scan_spatial437 import sample
from verify_sample403 import compare


def check(rows):
    if rows!=sample():
        raise ValueError('Mismatch between the aggregate Lean export and the individual receipts')
    if [(r['rule'],r['period']) for r in rows]!=[
            (r['rule'],r['period']) for r in records('spatial437.csv')]:
        raise ValueError('Spatial roster')
    proposal = [r for r in records('next-4000000.csv') if r['group']!='rigid']
    if len(proposal)!=8:
        raise ValueError('Expected eight')
    for planned,actual in zip(proposal,rows[427:435]):
        t,p = int(actual['clock']),int(actual['period'])
        if (planned['group']!=('first' if t+p<=3750000 else 'next') or
            [planned[k] for k in ('rule','T','p','dx','dy')]!=
            [actual[k] for k in ('rule','clock','period','dx','dy')] or
            int(planned['replay'])!=t+p):
            raise ValueError(actual)
    costs = records('spatial-cost18.csv')
    for planned,actual in zip(costs[2:4],rows[435:]):
        if (planned['rule']!=actual['rule'] or planned['period']!=actual['period'] or
            int(planned['replay'])!=int(actual['clock'])+int(actual['period'])):
            raise ValueError(actual)
    if len(costs)!=18 or [(r['rule'],r['period']) for r in costs]!=[
            (r['rule'],r['period']) for r in records('spatial-length18.csv')]:
        raise ValueError('Length roster')



def audit(reader=None,replay=False):
    names = 'batch aggregate records short_support no_three spatial afterwards interrupted regained'
    check_axioms(HERE,['Sample437'],['AtlasFrontier.Sample437.'+n for n in names.split()])

    def export(name):
        return run(HERE,'lake','env','lean','--run',name+'.lean',stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(export('Sample437Export'))))
    check(rows)
    if reader:
        compare(rows,reader)
    if replay:
        modules = ['Sample437']
        for name in modules:
            script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
            run(HERE,'lake','env','lean','--stdin',input=script)
            print('Replayed',name,flush=True)
    print('Matched 437 proofs, three plus five short walks and two more length tests.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reader',type=Path)
    parser.add_argument('--replay',action='store_true',help='also replay the new joins against built imports')
    args = parser.parse_args()
    run(HERE,'lake','build','Sample437')
    audit(args.reader,args.replay)
