"""Check and summarize the paired build/replay receipts from time_mature.py."""
from argparse import ArgumentParser
import csv
from math import isfinite
from pathlib import Path
import re
from statistics import median
from time_mature import JOBS, N, FIELDS
from scan_waits import require


def summary(path):
    with path.open() as source:
        rows = list(csv.DictReader(source))
    require(rows and tuple(rows[0])==FIELDS,'fields')
    samples = {(r['sample'],int(r['step']),int(r['round']),r['phase']):r for r in rows}
    rounds = max(k[2] for k in samples)
    require(1<=rounds<=3 and len(samples)==len(rows)==12*rounds,'design')
    for name,case,_ in JOBS:
        for size in (512,1024,2048):
            pairs = [[samples[name,size,r,k] for k in ('build','replay')] for r in range(1,rounds+1)]
            inputs = {(int(x['bytes']),x['sha256']) for pair in pairs for x in pair}
            require(len(inputs)==1,(name,size))
            length,digest = inputs.pop()
            require(length>0 and re.fullmatch('[0-9a-f]{64}',digest),'input')
            for pair in pairs:
                for x in pair:
                    require(all(0<float(x[k]) and isfinite(float(x[k])) for k in
                                ['wall_s','cpu_s','rss_mib']),'timing')
            def totals(col):
                return [sum(float(x[col]) for x in pair) for pair in pairs]
            times = totals('wall_s')
            cpu = median(totals('cpu_s'))
            peak = max(float(x['rss_mib']) for pair in pairs for x in pair)
            print(f'{name:7} {size:4} {length:7} {min(times):6.2f}–{max(times):6.2f} '
                  f'{median(times):6.2f} {cpu:6.2f} {N/median(times):5.1f} {peak:6.1f} '
                  f'{case[1]*cpu/N/3600:6.1f}')


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('csv',type=Path,nargs='?',default=Path(__file__).with_name('mature-timings.csv'))
    print('walk   spacing bytes   elapsed range    wall   CPU   moves/s MiB  CPU-h at late rate')
    summary(p.parse_args().csv)
