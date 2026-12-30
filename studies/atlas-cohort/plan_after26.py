"""Select the next 25 short candidates and the shortest remaining rigid case."""
import argparse
from prior_cut import before_control
from collections import Counter
import csv
from pathlib import Path
import sys

from verify_frontier import HERE


def select(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    before_control(rows)
    # Restore the previous roster after the new blank proofs enter the ledger.
    for r in rows:
        if r['study'] in ('Short 25','Rigid 25','Gap return','Short 30','Rigid 30','Short 16','Rigid 16','Short 18','Rigid 18'):
            r['blank_status'] = 'survey only'
    if (len({r['rule'] for r in rows})!=4880 or
            Counter(r['blank_status'] for r in rows)!={
                'survey only':676,'conditional on entrance':886,'proved from blank':3318}):
        raise ValueError('Expected the control-56 ledger')
    with (HERE/'gap-scan.csv').open() as f:
        scan = {r['rule']:r for r in csv.DictReader(f)}
    result, rigid = [], []
    for r in rows:
        w = r['rule']
        if r['blank_status']!='survey only' or w not in scan or r['primitive']!='1':
            continue
        x = scan[w]
        n = int(x['T'])+int(x['p'])
        if r['period']!=x['p'] or any(r[k]!=x[k] for k in ('dx','dy')) or n<=25000:
            raise ValueError('Unexpected entry '+w)
        if r['outcome']=='rigid':
            rigid.append(dict(group='rigid',replay=n,**x))
        elif n<=50000:
            result.append(dict(group='first' if n<=35000 else 'next',replay=n,**x))
    order = lambda x:(x['replay'],x['rule'])
    result.append(min(rigid,key=order))
    if (Counter(r['group'] for r in result)!={'first':10,'next':15,'rigid':1}
            or any(r['gaps']!='0' for r in result)
            or [sum(r['replay'] for r in result if r['group']==g) for g in ('first','next','rigid')]
            !=[299261,625362,68763]):
        raise ValueError('Changed next roster')
    return sorted(result,key=order)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    data = select(parser.parse_args().ledger)
    writer = csv.DictWriter(sys.stdout,fieldnames=data[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
