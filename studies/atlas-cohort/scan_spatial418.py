"""Extend the spatial census by fifteen independent literal simulations."""
import argparse
import csv
from collections import Counter
from pathlib import Path
import sys

from scan_spatial348 import classify, geometry
from scan_spatial403 import changes, sample as previous
from verify_short30 import records


def additions():
    return records('short3000-verified.csv') + records('grouped.csv')


def sample():
    rows = previous() + additions()
    if len(rows) != 418 or len({r['rule'] for r in rows}) != 418:
        raise ValueError('Expected 418 distinct spellings')
    return rows


def scan(atlas=None, full=False):
    roster = sample()
    if full:
        rows = list(map(classify, roster))
    else:
        # The preceding 403 have their own independent replay command.
        rows = [{k: v if k == 'rule' else int(v) for k, v in r.items()}
                for r in records('spatial403.csv')] + list(map(classify, additions()))
    if [(r['rule'], r['period']) for r in rows] != [(r['rule'], int(r['period'])) for r in roster]:
        raise ValueError('Mismatched spatial roster')
    if atlas:
        periods = geometry(atlas)
        if any(r['edges'] != periods[r['rule']] for r in rows):
            raise ValueError('Atlas drawing repeat differs')
    if Counter(map(changes, rows)) != {():361, (1,):25, (2,):13, (3,):19}:
        raise ValueError('Unexpected spatial comparisons')
    return rows


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas', type=Path, help='Atlas 538579e data directory')
    p.add_argument('--full', action='store_true', help='recompute the preceding 403 from blank too')
    args = p.parse_args()
    data = scan(args.atlas, args.full)
    out = csv.DictWriter(sys.stdout, data[0].keys(), lineterminator='\n')
    out.writeheader()
    out.writerows(data)
