"""Check 418 certified rows, the new forecasts, the 224 corners and the remaining 18 proposals."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess
from verify_frontier import HERE, check_axioms, run
from verify_short30 import records
from scan_spatial418 import sample
from verify_sample403 import compare


def check(rows):
    if rows!=sample():
        raise ValueError('Mismatch between the aggregate Lean export and the individual receipts')
    if [(r['rule'],r['period']) for r in rows]!=[
            (r['rule'],r['period']) for r in records('spatial418.csv')]:
        raise ValueError('Spatial roster')
    proposal = [r for r in records('next-3000000.csv') if r['group']!='rigid']
    if len(proposal)!=13:
        raise ValueError('Expected 13')
    for planned,actual in zip(proposal,rows[403:416]):
        t,p = int(actual['clock']),int(actual['period'])
        if (planned['group']!=('first' if t+p<=2750000 else 'next') or
            [planned[k] for k in ('rule','T','p','dx','dy')]!=
            [actual[k] for k in ('rule','clock','period','dx','dy')] or
            int(planned['replay'])!=t+p):
            raise ValueError(actual)
    costs = records('spatial-cost20.csv')
    for planned,actual in zip(costs,rows[416:]):
        if (planned['rule']!=actual['rule'] or planned['period']!=actual['period'] or
            int(planned['replay'])!=int(actual['clock'])+int(actual['period'])):
            raise ValueError(actual)
    if {r['rule'] for r in costs[2:]}!={r['rule'] for r in records('spatial-cost18.csv')}:
        raise ValueError('Remaining selection changed')


def check_corners(text):
    observed = []
    for r in records('waits-intervals.csv'):
        if r['rule']!='LLRLRRLRLLLRR':
            continue
        if r['shared']!=r['with_waits'] or not r['shared']:
            raise ValueError(r)
        for i in range(int(r['lo']),int(r['stop'])):
            observed.append([str(i),r['interrupted'],r['shared'] if r['count']=='3' else ''])
    if list(csv.reader(StringIO(text)))!=observed or sum(bool(r[-1]) for r in observed)!=16:
        raise ValueError('Changed period-224 overlaps')


def check_losses(text):
    observed = []
    for r in records('waits-intervals.csv'):
        if r['rule']!='LRLRRLRRLRRLRLL' or not r['rejections']:
            continue
        z,reason = r['rejections'].rsplit(':8:', 1)
        common, kept = set(r['shared'].split()), set(r['with_waits'].split())
        if (reason!='equal' or r['interrupted']!='6 7' or '-72:59' not in kept or
                z not in common or kept!=common-{z}):
            raise ValueError(r)
        observed.extend([str(i),r['rejections']] for i in range(int(r['lo']),int(r['stop'])))
    if len(observed)!=272 or list(csv.reader(StringIO(text)))!=observed:
        raise ValueError('Changed partial losses')


def audit(reader=None,replay=False):
    def export(script):
        return run(HERE,'lake','env','lean','--run',script+'.lean',stdout=subprocess.PIPE).stdout
    names = ('by_trials remainder complete sufficient reduced shorter two_cells economical source224 each_start '
             'all_interruptions waits four_corners batch aggregate records short_support no_three '
             'spatial afterwards interrupted universal waiting regained Corners.maximum Corners.listed '
             'Partial.exact_loss Partial.two Partial.waiting Partial.partner Partial.partial_loss '
             'Partial.removed Partial.survives Partial.six Corners.holds Corners.throughout Corners.exact_corner')
    check_axioms(HERE,['Sample418'],['AtlasFrontier.Sample418.'+n for n in names.split()] +
                 ['AtlasFrontier.LastFailure.GapBlank.'+n for n in ['first_iff','first_exists','include_waits']])
    rows = list(csv.DictReader(StringIO(export('Sample418Export'))))
    check(rows)
    check_corners(export('Sample418Corners'))
    check_losses(export('Sample418Partial'))
    if export('Sample418Readings').encode()!=(HERE/'residue-readings.csv').read_bytes():
        raise ValueError('Individual endpoint phases')
    if export('Sample418Probes').encode()!=(HERE/'spatial-probes18.csv').read_bytes():
        raise ValueError('Proposed probes')
    if export('Sample418Length').encode()!=(HERE/'spatial-length-probes.csv').read_bytes():
        raise ValueError('Shorter proposals')
    cost = records('spatial-length18.csv')
    if (list(csv.reader(StringIO(export('Sample418Lengths'))))!=[
            [r[k] for k in ('rule','period','span','comparisons')] for r in cost]
            or [(r['rule'],r['period']) for r in cost]!=[
                (r['rule'],r['period']) for r in records('spatial-cost18.csv')]
            or sum(int(r['reads'] or 0) for r in cost)!=112):
        raise ValueError('Length roster')
    if reader:
        compare(rows,reader)
    if replay:
        modules = ['TurmiteInterop.ResidueProbe','TurmiteInterop.VisitMass','GapBlank.First']+[
            'Sample418.'+f.stem for f in sorted((HERE/'Sample418').glob('*.lean'))]+['Sample418']
        for name in modules:
            script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
            run(HERE,'lake','env','lean','--stdin',input=script)
            print('Replayed',name,flush=True)
    print('Matched 418 proofs, the selections of 7, 6 and 2, the period-224 overlaps and both sets of proposals (39 and 22).')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reader',type=Path)
    parser.add_argument('--replay',action='store_true',help='also replay the new joins against built imports')
    args = parser.parse_args()
    run(HERE,'lake','build','Sample418')
    audit(args.reader,args.replay)
