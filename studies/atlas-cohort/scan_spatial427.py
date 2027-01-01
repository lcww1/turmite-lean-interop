"""Extend the spatial census by nine independent literal simulations."""
import argparse
import csv
from collections import Counter
from pathlib import Path
import sys

from scan_spatial348 import classify, geometry
from scan_spatial418 import changes, sample as previous
from verify_short30 import records


def additions():
    return records('short3500-verified.csv') + records('by-length.csv')


def sample():
    rows = previous() + additions()
    if len(rows) != 427 or len({r['rule'] for r in rows}) != 427:
        raise ValueError('Expected 427 distinct spellings')
    return rows


def scan(atlas=None, full=False):
    roster = sample()
    if full:
        rows = list(map(classify, roster))
    else:
        # The preceding 418 have their own independent replay command.
        rows = [{k: v if k == 'rule' else int(v) for k, v in r.items()}
                for r in records('spatial418.csv')] + list(map(classify, additions()))
    if [(r['rule'], r['period']) for r in rows] != [(r['rule'], int(r['period'])) for r in roster]:
        raise ValueError('Mismatched spatial roster')
    if atlas:
        periods = geometry(atlas)
        if any(r['edges'] != periods[r['rule']] for r in rows):
            raise ValueError('Atlas drawing repeat differs')
    if Counter(map(changes, rows)) != {():368, (1,):26, (2,):14, (3,):19}:
        raise ValueError('Unexpected spatial comparisons')
    return rows


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas', type=Path, help='Atlas 538579e data directory')
    p.add_argument('--full', action='store_true', help='recompute the preceding 418 from blank too')
    args = p.parse_args()
    data = scan(args.atlas, args.full)
    out = csv.DictWriter(sys.stdout, data[0].keys(), lineterminator='\n')
    out.writeheader()
    out.writerows(data)
