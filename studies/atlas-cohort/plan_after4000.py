"""Rank the next ordinary candidates separately from the wide-period queue."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

from verify_frontier import HERE


def select(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    if len(rows)!=4880 or len({r['rule'] for r in rows})!=4880:
        raise ValueError('Expected the 4,880-label ledger')
    with (HERE/'gap-scan.csv').open() as f:
        scan = {r['rule']:r for r in csv.DictReader(f)}
    result, rigid = [], []
    for r in rows:
        w = r['rule']
        if r['blank_status']!='survey only' or w not in scan or r['primitive']!='1':
            continue
        x = scan[w]
        n = int(x['T'])+int(x['p'])
        if r['period']!=x['p'] or any(r[k]!=x[k] for k in ('dx','dy')):
            raise ValueError('Unexpected entry '+w)
        if n<=4000000:
            raise ValueError('Earlier standard case still open '+w)
        if r['outcome']=='rigid':
            rigid.append(dict(group='rigid',replay=n,**x))
        elif n<=4500000:
            result.append(dict(group='first' if n<=4250000 else 'next',replay=n,**x))
    order = lambda x:(x['replay'], x['rule'])
    result.append(min(rigid,key=order))
    if (Counter(r['group'] for r in result)!={'first':6,'next':5,'rigid':1}
            or [(r['rule'],r['gaps'],r['failures']) for r in result if r['gaps']!='0']!=
                [('LLLRLLRLRRRRRLR','1','4212465-4212624')]
            or [sum(r['replay'] for r in result if r['group']==g) for g in ('first','next','rigid')]
                != [24660026,21911389,19342293]):
        raise ValueError('Changed next roster')
    return sorted(result,key=order)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    data = select(parser.parse_args().ledger)
    writer = csv.DictWriter(sys.stdout,fieldnames=data[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
