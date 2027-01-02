"""Numerical follow-up roster through T+p ≤ 15,000 using the 35,252 ledger."""
import argparse
from prior_cut import before_2500
from collections import Counter
import csv
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def select(path):
    with path.open() as f:
        ledger = list(csv.DictReader(f))
    before_2500(ledger)
    with (HERE/'gap-scan.csv').open() as f:
        scan = {r['rule']:r for r in csv.DictReader(f)}
    open_rows = [r for r in ledger if r['priority']=='4' and
                 (r['blank_status']=='survey only' or r['study'] in ('Short 38','LR powers','Short 26','Rigid short','Joint wraps','Short 25','Rigid 25','Gap return','Short 30','Rigid 30','Short 16','Rigid 16','Short 18','Rigid 18','Short 19','Rigid 19','Through 350k','Through 508349','Through 700k','Through 1M','Through 1.3M','Through 1.6M','Corner switch','Through 2M','Gain finish','Period 328'))]
    if len(ledger)!=4880 or len({r['rule'] for r in ledger})!=4880 or len(open_rows)!=748:
        raise ValueError('Expected the 35,252, control-48 or control-56 ledger')
    records = []
    for row in open_rows:
        w = row['rule']
        r = scan.get(w)
        if not r or (moves:=int(r['T'])+int(r['p']))>15000:
            continue
        if (moves<=5000 or row['outcome']!='flexible' or r['p']!=row['period']
                or any(r[k]!=row[k] for k in ('dx','dy'))):
            raise ValueError('Inconsistent candidate '+w)
        if row['primitive']=='1':
            group = 'first' if moves<=10000 else 'next'
            if r['gaps']!='0':
                raise ValueError('Unexpected gap')
        else:
            group = 'powers'
            if (w not in {'LR'*k for k in range(2,7)} or r['T']!='10077' or
                    r['gaps']!='1' or r['failures']!='10153-10180'):
                raise ValueError('Changed LR prediction')
        records.append(dict(group=group,replay=moves,**r))
    if (Counter(r['group'] for r in records)!={'first':22,'next':16,'powers':5}
            or sum(r['replay'] for r in records if r['group']=='first')!=151584
            or sum(r['replay'] for r in records)!=407817):
        raise ValueError('Unexpected next sample')
    return sorted(records,key=lambda r:(r['group'],r['replay'],r['rule']))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    rows = select(parser.parse_args().ledger)
    out = csv.DictWriter(sys.stdout,fieldnames=rows[0],lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
