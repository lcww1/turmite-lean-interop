"""Audit the 403 proof records, the selected 17 and the offline reader."""
from argparse import ArgumentParser
import csv
import io
from pathlib import Path
import subprocess

from scan_spatial403 import sample
from verify_frontier import HERE, check_axioms, run
from verify_short30 import records


def check(rows):
    if rows != sample():
        raise ValueError('The 403 rows do not match the independent receipts')
    candidates = [r for r in records('next-2500000.csv') if r['group'] != 'rigid']
    planned = [(x['rule'], int(x['T']), int(x['p']), int(x['dx']), int(x['dy']),
                int(x['replay']), x['group']) for x in candidates]
    def item(r):
        t, p, u, v = (int(r[k]) for k in ('clock','period','dx','dy'))
        return (r['rule'], t, p, u, v, t+p, 'first' if t+p <= 2200000 else 'next')
    actual = sorted(map(item, rows[381:396]+rows[400:402]), key=lambda x: x[5])
    if len(actual)!=17 or planned!=actual:
        raise ValueError('The preselected 17 differ from the proof export')
    if [(r['rule'], r['period']) for r in rows] != [
            (r['rule'], r['period']) for r in records('spatial403.csv')]:
        raise ValueError('Spatial roster changed')


def compare(rows, path):
    page = path.read_text(encoding='utf-8')
    start = page.index('rule,trace,primitive,period,')
    reader = csv.DictReader(io.StringIO(page[start:page.index('</script>',start)]))
    if list(reader) != rows:
        raise ValueError('The reader differs from the 403 proofs')


def audit(reader=None, replay=False):
    """Check a built Sample403, including when component builds are distributed."""
    names = 'residue by_residues probes count_period no_count_drop first_nine seventeen aggregate records no_three update applied screen_residues sufficient spatial extra_pass interrupted'
    check_axioms(HERE, ['Sample403'], ['AtlasFrontier.Sample403.' + n for n in names.split()] +
                 ['TurmiteInterop.Itinerary.Residue.' + n for n in ['step_total','grouped','isolated']])
    data = run(HERE, 'lake', 'env', 'lean', '--run', 'Sample403Export.lean', stdout=subprocess.PIPE).stdout
    probes = run(HERE, 'lake', 'env', 'lean', '--run', 'Sample403Probes.lean', stdout=subprocess.PIPE).stdout
    if probes != (HERE/'spatial-probes20.csv').read_text():
        raise ValueError('Changed conditional count comparisons')
    rows = list(csv.DictReader(io.StringIO(data)))
    check(rows)
    if reader:
        compare(rows, reader)
    if replay:
        for name in ['TurmiteInterop.VisitResidues', 'Sample403.Residue', 'Sample403.Eight',
                     'Sample403.Wide', 'Sample403.Pending', 'Sample403']:
            script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
            run(HERE, 'lake', 'env', 'lean', '--stdin', input=script)
            print('Replayed', name)
    print('Verified all 403 proof exports and the original selections of nine and seventeen.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--reader', type=Path, help='compare every field with a rendered reader')
    p.add_argument('--replay', action='store_true', help='kernel replay of the new modules against compiled imports')
    args = p.parse_args()
    run(HERE, 'lake', 'build', 'Sample403')
    audit(args.reader, args.replay)
