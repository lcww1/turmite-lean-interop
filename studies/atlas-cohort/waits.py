"""Build a self-contained numerical overlap explorer. No third-party dependencies."""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path

from scan_waits import HERE, measure, read, require, write


def build():
    rows = []
    grouped = defaultdict(list)
    for row in read('waits-intervals.csv'):
        for k in ['lo','stop','count','bound']:
            row[k] = int(row[k])
        rows.append(row)
        grouped[row['rule']].append(row)
    require(write(list(measure(rows)))==(HERE/'waits45.csv').read_text(),'Changed wait totals')
    require(len(rows)==1075 and len(grouped)==45,'Incomplete survey')
    info = {r['rule']:dict(r,T=int(r['T']),p=int(r['p'])) for r in read('gap-scan.csv')}
    data = {w:dict(rows=rs,stats=stats,clock=info[w])
            for stats in measure(rows) for w in [stats['rule']] for rs in [grouped[w]]}
    page = (HERE/'waits.html.in').read_text()
    payload = json.dumps(data,separators=(',',':')).replace('<','\\u003c')
    require(page.count('__DATA__')==1,'Data slot')
    return page.replace('__DATA__',payload)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.parse_args().output.write_text(build())
