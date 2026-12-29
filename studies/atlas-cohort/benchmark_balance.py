"""Replicate the whole and segmented Lean comparisons in forward and reverse order.

Use --run with --clock to write a fresh session CSV. The default validates
both saved sessions. See BALANCE.md for the designs and measured quantities.
"""
import argparse
import csv
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

import benchmark_repack as base
from benchmark_repack import FIELDS, HERE, WORD

SMALL = base.CLOCK
LARGE = 8388608
SOURCE = {SMALL: base.SOURCE, LARGE: (-136,-120,256,256)}
TARGET = {SMALL: base.TARGET, LARGE: (-134,-110,253,246)}
SUPPORT = {SMALL: 29966, LARGE: 46183}
DESIGN = {SMALL: 'BCA', LARGE: 'ACB'}


def replay(clock):
    if clock==SMALL:
        return base.replay()
    if clock!=LARGE:
        raise ValueError('Unexpected control')
    return base.replay(clock=clock,before=SOURCE[clock],after=TARGET[clock],
                       expected=(-112,36,49254,SUPPORT[clock]),tight=True)


def modules(clock,counts,method):
    return base.modules(counts,method,source=SOURCE[clock],target=TARGET[clock],
                        support=SUPPORT[clock])


def jobs(clock,inputs,counts):
    first = DESIGN[clock]
    design = [(1,first),(2,first[::-1])]
    yield from base.scheduled(inputs,counts,design,clock,SOURCE[clock],TARGET[clock],SUPPORT[clock])


def session(folder,clock):
    inputs,counts = replay(clock)
    base.time_jobs(folder,inputs,counts,jobs(clock,inputs,counts))


def validate(clock,path=None):
    """Audit one two-round session. Reversing the order reverses every pair."""
    with Path(path or HERE/f'balance-{clock}.csv').open(newline='') as f:
        reader = csv.DictReader(f,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Changed fields')
        rows = list(reader)
    if len(rows)!=24:
        raise ValueError('Expected 24 processes')
    inputs,counts = replay(clock)
    values = base.validate_measurements(rows,jobs(clock,inputs,counts))
    if len(values)!=24:
        raise ValueError('Incomplete paired rounds')
    return values


def summary(values):
    """Each percentage is computed within each round before taking its median."""
    entries = []
    for module in ('Transfer','Population'):
        for stage in ('check','replay'):
            entry = dict(module=module,stage=stage,rounds=2)
            for key,label,unit,scale in [('wall_s','time','s',1),('rss_bytes','rss','mib',2**20)]:
                seq = {}
                for m in 'ABC':
                    seq[m] = [values[t,m,module,stage][key]/scale for t in (1,2)]
                    entry[m+'_'+unit] = median(seq[m])
                for pair in ('AB','AC','BC'):
                    ratios = [100*(b/a-1) for a,b in zip(*(seq[m] for m in pair))]
                    entry[pair+'_'+label+'_pct'] = median(ratios)
                    entry[pair+'_'+label+'_range'] = min(ratios),max(ratios)
            entries.append(entry)
    return entries


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--run',action='store_true',help='write 24 measurements to standard output')
    group.add_argument('--input',type=Path,help='check an alternative session CSV')
    parser.add_argument('--clock',type=int,choices=(SMALL,LARGE))
    args = parser.parse_args()
    if (args.run or args.input) and args.clock is None:
        parser.error('select --clock for --run or --input')
    if args.run:
        with TemporaryDirectory(prefix='balance-') as tmp:
            session(Path(tmp),args.clock)
    else:
        for clock in ([args.clock] if args.clock else [SMALL,LARGE]):
            data = validate(clock,args.input)
            print('Validated',len(data),'processes at',clock,'moves.')
            for row in summary(data):
                print(row)
