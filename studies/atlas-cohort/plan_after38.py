"""Numerical priorities after the first 100 primitive short proofs."""
import argparse
from prior_cut import before_control
from collections import Counter
import csv
from pathlib import Path
import sys

from verify_wrap import GAINS, HERE


def select(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    before_control(rows)
    with (HERE/'gap-scan.csv').open() as f:
        scan = {r['rule']:r for r in csv.DictReader(f)}
    # Reconstruct the earlier roster even after these proofs enter the ledger.
    for r in rows:
        if r['study'] in ('Short 26','Rigid short','Joint wraps','Short 25','Rigid 25','Gap return','Short 30','Rigid 30','Short 16','Rigid 16','Short 18','Rigid 18'):
            r['blank_status'] = 'survey only'
    if (len({r['rule'] for r in rows})!=4880 or
            Counter(r['blank_status'] for r in rows)!={
            'survey only':705,'conditional on entrance':886,'proved from blank':3289}):
        raise ValueError('Expected the ledger after the Short38 and LR proofs')
    result = []
    for row in rows:
        w = row['rule']
        if row['blank_status']!='survey only' or w not in scan:
            continue
        x = scan[w]
        n = int(x['T'])+int(x['p'])
        if (row['period']!=x['p'] or any(row[k]!=x[k] for k in ('dx','dy')) or n<=15000):
            raise ValueError('Unexpected survey entry '+w)
        if n<=25000:
            if row['primitive']!='1' or x['gaps']!='0' or row['outcome']!='flexible':
                raise ValueError('Unexpected short case '+w)
            group = 'first' if n<=20000 else 'next'
        elif w in GAINS:
            group = 'joint wrap' if GAINS[w] else 'gain only'
        elif row['outcome']=='rigid' and n<=50000:
            group = 'rigid'
        else:
            continue
        result.append(dict(group=group,replay=n,**x))
    if (Counter(r['group'] for r in result)!={
            'first':14,'next':12,'rigid':1,'joint wrap':2,'gain only':1} or
            sum(r['replay'] for r in result if r['group']=='first')!=244359 or
            sum(r['replay'] for r in result if r['group']=='next')!=268231):
        raise ValueError('Changed selection')
    return sorted(result,key=lambda x:(x['replay'],x['rule']))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    data = select(parser.parse_args().ledger)
    writer = csv.DictWriter(sys.stdout,fieldnames=data[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(data)
