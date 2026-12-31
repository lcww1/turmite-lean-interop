"""Rank the next short flexible predictions and the shortest rigid control."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

from verify_frontier import HERE
from prior_cut import before_1300


def select(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    before_1300(rows)
    if (len({r['rule'] for r in rows}) != 4880 or
            Counter(r['blank_status'] for r in rows) != {
                'survey only':468, 'conditional on entrance':885, 'proved from blank':3527}):
        raise ValueError('Expected the ledger after ShortMillion')
    with (HERE/'gap-scan.csv').open() as f:
        scan = {r['rule']:r for r in csv.DictReader(f)}
    result, rigid = [], []
    for r in rows:
        w = r['rule']
        if r['blank_status'] != 'survey only' or w not in scan or r['primitive'] != '1':
            continue
        x = scan[w]
        n = int(x['T']) + int(x['p'])
        if r['period'] != x['p'] or any(r[k] != x[k] for k in ('dx','dy')) or n <= 1000000:
            raise ValueError('Unexpected entry '+w)
        if r['outcome'] == 'rigid':
            rigid.append(dict(group='rigid',replay=n,**x))
        elif n <= 1300000:
            result.append(dict(group='first' if n <= 1150000 else 'next',replay=n,**x))
    order = lambda x:(x['replay'], x['rule'])
    result.append(min(rigid,key=order))
    if (Counter(r['group'] for r in result) != {'first':9,'next':8,'rigid':1}
            or any(r['gaps']!='0' for r in result)
            or [sum(r['replay'] for r in result if r['group']==g) for g in ('first','next','rigid')]
            != [9763030,9647811,19342293]):
        raise ValueError('Changed next roster')
    return sorted(result,key=order)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    data = select(parser.parse_args().ledger)
    writer = csv.DictWriter(sys.stdout,fieldnames=data[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
