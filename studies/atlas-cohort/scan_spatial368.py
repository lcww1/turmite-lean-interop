"""Recompute the 368 spatial profiles and test for simultaneous reductions."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

from scan_spatial348 import classify,geometry
from verify_short30 import records


def sample():
    rows = []
    for n in (62,38,26,25,30,16,18,19,350,508,700,'-million',1300,1600):
        rows += records(f'short{n}-verified.csv')
    for name in ('wrap-cases','return60','gap328'):
        rows += records(name+'-verified.csv')
    if len(rows)!=368 or len({r['rule'] for r in rows})!=368:
        raise ValueError('Wrong sample')
    return rows


def changes(row):
    values = [int(row[k]) for k in ('ordered','multiplicity','phases','forced')]
    return tuple(i for i,(a,b) in enumerate(zip(values,values[1:]),1) if b<a)


def scan(atlas=None):
    rows = list(map(classify,sample()))
    if atlas:
        periods = geometry(atlas)
        if any(row['edges']!=periods[row['rule']] for row in rows):
            raise ValueError('Atlas drawing repeat differs')
    if Counter(map(changes,rows))!={():320,(1,):19,(2,):11,(3,):18}:
        raise ValueError('Unexpected spatial period reductions')
    if Counter(map(changes,rows[344:364]))!={():16,(1,):2,(2,):1,(3,):1}:
        raise ValueError('Unexpected new reductions')
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='Atlas 538579e data directory')
    data = scan(parser.parse_args().atlas)
    out = csv.DictWriter(sys.stdout,data[0].keys(),lineterminator='\n')
    out.writeheader()
    out.writerows(data)
