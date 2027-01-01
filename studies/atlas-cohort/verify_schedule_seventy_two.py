"""Audit the complete 866-record schedule, retaining the two distinct typed outputs.

This is a large release check. For the new 512-block pilot alone, run verify_pilot_seventy_two.py.
"""
import csv
from io import StringIO
import subprocess

from verify_sparse import HERE, check_axioms, run

NAMES = ['AtlasFrontier.Short.ScheduleSeventyTwo.'+name for name in (
    'unchanged replacement retained exact_schedule paired exact_plans horizons '
    'scheduled_bounds pilot_plan resume_plan').split()]


def compare(previous, replacement, pilot):
    def rows(raw):
        return list(csv.DictReader(StringIO(raw)))

    old, new, single = map(rows, (previous, replacement, pilot))
    if len(old) != 866 or len(new) != 866 or len({r['rule'] for r in new}) != 866:
        raise ValueError('Invalid schedule size or duplicate rule')
    if (single != [dict(rule='LLRRRLLLLLLRRLRL',clock='100393112',steps='75497472')] or
            old[93] != dict(single[0],steps='67108864') or new != old[:93]+single+old[94:]):
        raise ValueError('Unexpected change to scheduled prefixes')
    if new[238] != dict(rule='LLRRRRLRRLRLRLRR',clock='102375435',steps='102375435'):
        raise ValueError('Completed control changed')
    if (sum(int(r['steps']) for r in new) != 206571834 or
            sum(int(r['clock'])-int(r['steps']) for r in new) != 1675117632779):
        raise ValueError('Incorrect move totals')
    print('Checked 866 records. Index 93 gained 8,388,608 moves. Index 238 remains complete.')


def main():
    run(HERE,'lake','build','ScheduleSeventyTwo')
    check_axioms(HERE,['ScheduleSeventyTwo'],NAMES)
    run(HERE,'lake','env','leanchecker','--verbose','ScheduleSeventyTwo')
    compare(*(run(HERE,'lake','env','lean','--run',file+'.lean',stdout=subprocess.PIPE).stdout
              for file in ('ScheduleSixtyFourExport','ScheduleSeventyTwoExport','PilotSeventyTwoExport')))


if __name__ == '__main__':
    main()
