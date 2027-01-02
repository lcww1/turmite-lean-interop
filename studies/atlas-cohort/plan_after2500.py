"""Rank the next ordinary candidates separately from the wide-period queue."""
import argparse
from prior_cut import before_3000
from collections import Counter
import csv
from pathlib import Path
import sys

from verify_frontier import HERE


def select(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    before_3000(rows)
    if len(rows)!=4880 or len({r['rule'] for r in rows})!=4880:
        raise ValueError('Expected the 4,880-label ledger')
    with (HERE/'gap-scan.csv').open() as f:
        scan = {r['rule']:r for r in csv.DictReader(f)}
    with (HERE/'next-2500000.csv').open() as f:
        wide = {r['rule'] for r in csv.DictReader(f) if int(r['p']) in (790488,66742)}
    result, rigid = [], []
    for r in rows:
        w = r['rule']
        if r['blank_status']!='survey only' or w not in scan or r['primitive']!='1':
            continue
        x = scan[w]
        n = int(x['T'])+int(x['p'])
        if r['period']!=x['p'] or any(r[k]!=x[k] for k in ('dx','dy')):
            raise ValueError('Unexpected entry '+w)
        if w in wide:
            continue
        if n<=2500000:
            raise ValueError('Earlier standard case still open '+w)
        if r['outcome']=='rigid':
            rigid.append(dict(group='rigid',replay=n,**x))
        elif n<=3000000:
            result.append(dict(group='first' if n<=2750000 else 'next',replay=n,**x))
    order = lambda x:(x['replay'], x['rule'])
    result.append(min(rigid,key=order))
    if (Counter(r['group'] for r in result)!={'first':7,'next':6,'rigid':1}
            or any(r['gaps']!='0' for r in result)
            or [sum(r['replay'] for r in result if r['group']==g) for g in ('first','next','rigid')]
            != [18553049,17246094,19342293]):
        raise ValueError('Changed next roster')
    return sorted(result,key=order)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    data = select(parser.parse_args().ledger)
    writer = csv.DictWriter(sys.stdout,fieldnames=data[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
