"""Recompute the 400 spatial profiles and test for simultaneous reductions."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

from scan_spatial348 import classify,geometry
from scan_spatial385 import sample as earlier,changes
from verify_short30 import records


def sample():
    old = earlier()
    rows = old[:381]+records('short2500-verified.csv')+old[381:]
    if len(rows)!=400 or len({r['rule'] for r in rows})!=400:
        raise ValueError('Wrong sample')
    return rows


def scan(atlas=None):
    rows = list(map(classify,sample()))
    if atlas:
        periods = geometry(atlas)
        if any(row['edges']!=periods[row['rule']] for row in rows):
            raise ValueError('Atlas drawing repeat differs')
    if Counter(map(changes,rows))!={():347,(1,):23,(2,):12,(3,):18}:
        raise ValueError('Unexpected spatial period reductions')
    if Counter(map(changes,rows[381:396]))!={():14,(1,):1}:
        raise ValueError('Unexpected new reductions')
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='Atlas 538579e data directory')
    data = scan(parser.parse_args().atlas)
    out = csv.DictWriter(sys.stdout,data[0].keys(),lineterminator='\n')
    out.writeheader()
    out.writerows(data)
