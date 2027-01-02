"""Join the pinned survey to each study's export. This crosswalk is computational."""
import argparse
import json
import os
from collections import Counter
import csv
from io import StringIO
from pathlib import Path
import subprocess

from verify_frontier import HERE, FRONTIER, SURVEY, check_receipt, run


def lean_rows(script, *args):
    output = run(HERE,'lake','env','lean','--run',script,*args,stdout=subprocess.PIPE).stdout
    return parse_export(output)


def parse_export(output):
    """A single ordered target list can exceed the standard CSV field limit."""
    limit = csv.field_size_limit()
    try:
        csv.field_size_limit(max(limit,len(output)))
        return list(csv.DictReader(StringIO(output)))
    finally:
        csv.field_size_limit(limit)


def ledger():
    return _ledger(lean_rows)


def _ledger(lean_rows):
    with SURVEY.open() as stream:
        source = list(csv.DictReader(stream))
    table = {r['rule']:r for r in source}
    if len(table)!=len(source) or len(source)!=4880:
        raise ValueError('Unexpected survey')
    frontier = {r['rule'] for r in FRONTIER}
    receipts = {
        'FrontierExport.lean': 'frontier-replay.csv',
        'ShortExport.lean': 'short-replay.csv',
        'Frontier256Export.lean': 'frontier256-replay.csv',
        'Frontier320Export.lean': 'frontier320-replay.csv',
        'Frontier420Export.lean': 'frontier420-replay.csv',
        'Frontier576Export.lean': 'frontier576-replay.csv',
        'Frontier726Export.lean': 'frontier726-replay.csv',
        'Frontier876Export.lean': 'frontier876-replay.csv',
        'Frontier1124Export.lean': 'frontier1124-replay.csv',
        'Frontier1296Export.lean': 'frontier1296-replay.csv',
        'Frontier1662Export.lean': 'frontier1662-replay.csv',
        'Frontier2060Export.lean': 'frontier2060-replay.csv',
        'Frontier3048Export.lean': 'frontier3048-replay.csv',
        'Frontier3884Export.lean': 'frontier3884-replay.csv',
        'Frontier6668Export.lean': 'frontier6668-replay.csv',
        'Frontier12396Export.lean': 'frontier12396-replay.csv',
        'Frontier35252Export.lean': 'frontier35252-replay.csv',
        'Frontier24504Export.lean': 'frontier24504-replay.csv',
    }
    checked = {}
    for priority,label,script,args in [
        (2,'Prefix census','Export.lean',[]),
        (3,'Frontier pilot and rigid subgroup','FrontierExport.lean',[]),
        (3,'Short frontier','ShortExport.lean',[]),
        (3,'Frontier through 256','Frontier256Export.lean',[]),
        (3,'Frontier through 320','Frontier320Export.lean',[]),
        (3,'Frontier through 420','Frontier420Export.lean',[]),
        (3,'Frontier through 576','Frontier576Export.lean',[]),
        (3,'Frontier through 726','Frontier726Export.lean',[]),
        (3,'Frontier through 876','Frontier876Export.lean',[]),
        (3,'Frontier through 1124','Frontier1124Export.lean',[]),
        (3,'Frontier through 1296','Frontier1296Export.lean',[]),
        (3,'Frontier through 1662','Frontier1662Export.lean',[]),
        (3,'Frontier through 2060','Frontier2060Export.lean',[]),
        (3,'Frontier through 3048','Frontier3048Export.lean',[]),
        (3,'Frontier through 3884','Frontier3884Export.lean',[]),
        (3,'Frontier through 6668','Frontier6668Export.lean',[]),
        (3,'Frontier through 12396','Frontier12396Export.lean',[]),
        (3,'Frontier through 24504','Frontier24504Export.lean',[]),
        (3,'Frontier through 35252','Frontier35252Export.lean',[]),
        (4,'Period 328','Gap328Export.lean',[]),
        (4,'Gain finish','GainFinishExport.lean',[]),
        (4,'Through 4M','Short4000Export.lean',[]),
        (4,'More length residues','NextLengthExport.lean',[]),
        (4,'Through 3.5M','Short3500Export.lean',[]),
        (4,'Length residues','ByLengthExport.lean',[]),
        (4,'Through 3M','Short3000Export.lean',[]),
        (4,'Grouped residues','GroupedExport.lean',[]),
        (4,'Through 2.5M','Short2500Export.lean',[]),
        (4,'Through 2.5M','Short2500WideExport.lean',[]),
        (4,'Ten interruptions','TenEntryExport.lean',[]),
        (4,'Through 2M','Short2000Export.lean',[]),
        (4,'Corner switch','SwitchJoinExport.lean',[]),
        (4,'Through 1.6M','Short1600Export.lean',[]),
        (4,'Through 1.3M','Short1300Export.lean',[]),
        (4,'Through 1M','ShortMillionExport.lean',[]),
        (4,'Through 700k','Short700Export.lean',[]),
        (4,'Through 508349','Short508Export.lean',[]),
        (4,'Through 350k','Short350Export.lean',[]),
        (4,'Short 19','Short19Export.lean',[]),
        (4,'Rigid 19','Rigid19Export.lean',[]),
        (4,'Short 18','Short18Export.lean',[]),
        (4,'Rigid 18','Rigid18Export.lean',[]),
        (4,'Short 16','Short16Export.lean',[]),
        (4,'Rigid 16','Rigid16Export.lean',[]),
        (4,'Short 30','Short30Export.lean',[]),
        (4,'Rigid 30','Rigid30Export.lean',[]),
        (4,'Short 25','Short25Export.lean',[]),
        (4,'Rigid 25','Rigid25Export.lean',[]),
        (4,'Gap return','Return60Export.lean',[]),
        (4,'Short 26','Short26Export.lean',[]),
        (4,'Rigid short','RigidShortExport.lean',[]),
        (4,'Joint wraps','WrapCasesExport.lean',[]),
        (4,'Short 38','Short38Export.lean',[]),
        (4,'LR powers','LRPowersExport.lean',[]),
        (4,'Short 62','Short62Export.lean',[]),
        (4,'Segmented replay','FinalRExport.lean',[]),
        (4,'Segmented replay','LastFailureExport.lean',[]),
        (4,'Single right family','SingleRightExport.lean',[]),
        (4,'Segmented replay','ElevenExport.lean',[]),
        (4,'Segmented replay','TwelveExport.lean',[]),
        (4,'Segmented replay','Pair259Export.lean',[]),
        (4,'Segmented replay','ThirteenExport.lean',[]),
        (4,'Rigid control','Export.lean',['--control']),
        (4,'Segmented replay','ShortExport.lean',['--complete'])]:
        exported = lean_rows(script,*args)
        if priority == 3:
            check_receipt(exported, HERE/receipts[script])
        for r in exported:
            w = r['rule']
            if w in checked or any(r[k]!=v for k,v in table[w].items()):
                raise ValueError('Duplicate or inconsistent '+w)
            if (w in frontier) != (priority == 3):
                raise ValueError('Inconsistent route for '+w)
            checked[w] = (priority,label,r.get('clock',''))
    # Read actual lengths from proof-carrying records. A longer checked
    # endpoint replaces the earlier endpoint for its literal word.
    schedule = lean_rows('ScheduleSeventyTwoExport.lean')
    # This export typechecks both a blank classification and an eventual
    # minimum-visits certificate specifically for schedule[238]. Do not
    # infer either conclusion from a numerical equality of clock values.
    completed = 'LLRRRRLRRLRLRLRR'
    if len(schedule)!=866 or schedule[238] != dict(rule=completed,clock='102375435',steps='102375435'):
        raise ValueError('Changed identity or length of the completed control')
    if schedule[93]!=dict(rule='LLRRRLLLLLLRRLRL',clock='100393112',steps='75497472'):
        raise ValueError('Changed period-172 pilot')
    prefixes = {r['rule']:int(r['steps']) for r in schedule}
    planned = {w for w,(_,study,_) in checked.items()
               if study == 'Short frontier' or study.startswith('Frontier through ')}
    if len(schedule) != 866 or len(prefixes) != 866 or set(prefixes) != planned:
        raise ValueError('Incomplete or repeated prefix')
    for r in schedule:
        if checked[r['rule']][2] != r['clock'] or not 0 < int(r['steps']) <= int(r['clock']):
            raise ValueError('Inconsistent prefix for '+r['rule'])
    rows = []
    for r in source:
        w = r['rule']
        fallback = (3 if w in frontier else 4,'','')
        priority,label,clock = checked.get(w,fallback)
        status = 'survey only'
        if label:
            status = 'conditional on entrance' if priority==3 and w!=completed else 'proved from blank'
        prefix = prefixes.get(w, '')
        rows.append(dict(r,priority=priority,study=label,blank_status=status,
                         numerical_entry='matched' if label and priority==3 else '',
                         segmented_clock=clock if label in ('Short 62','Short 38','Short 26','Rigid short','Joint wraps','Short 25','Rigid 25','Gap return','Short 30','Rigid 30','Short 16','Rigid 16','Short 18','Rigid 18','Short 19','Rigid 19','Through 350k','Through 508349','Through 700k','Through 1M','Through 1.3M','Through 1.6M','Corner switch','Through 2M','Through 2.5M','Through 3M','Grouped residues','Through 3.5M','Length residues','Through 4M','More length residues','Ten interruptions','Gain finish','Period 328','LR powers','Segmented replay') else '',
                         family_clock=clock if label=='Single right family' else '',
                         entrance_clock=clock if priority==3 else '',
                         checked_prefix=prefix,
                         remaining_moves=int(clock)-prefix if prefix else ''))
    expected = {
        (2,'proved from blank','flexible'): 3171,
        (3,'proved from blank','flexible'): 1,
        (3,'conditional on entrance','flexible'): 866,
        (3,'conditional on entrance','rigid'): 19,
        (4,'proved from blank','flexible'): 455,
        (4,'proved from blank','rigid'): 8,
        (4,'survey only','flexible'): 354,
        (4,'survey only','rigid'): 6,
    }
    if Counter((r['priority'], r['blank_status'], r['outcome']) for r in rows) != expected:
        raise ValueError('Unexpected breakdown by priority, proof status and outcome')
    if (sum(prefixes.values()) != 206571834 or
            sum(r['remaining_moves'] or 0 for r in rows) != 1675117632779):
        raise ValueError('Unexpected number of certified prefix moves')
    return rows


def write_progress(output, tracker, lean_rows):
    rows = _ledger(lean_rows)
    with output.open('x') as out:
        writer=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    if tracker:
        from tracker import generate
        generate(tracker, rows, lean_rows('Detail576Export.lean'),
                 lean_rows('Detail726Export.lean'),lean_rows('Hits726Export.lean'),
                 lean_rows('Detail876Export.lean'),lean_rows('Hits876Export.lean'),
                 lean_rows('Trace876Export.lean'),
                 lean_rows('Detail1124Export.lean'),lean_rows('Hits1124Export.lean'),
                 lean_rows('Trace1124Export.lean'),lean_rows('Detail1296Export.lean'),
                 lean_rows('Detail1662Export.lean'),lean_rows('Detail2060Export.lean'),
                 lean_rows('Detail3048Export.lean'),
                 lean_rows('Detail3884Export.lean'),lean_rows('Detail6668Export.lean'),
                 lean_rows('Detail12396Export.lean'),lean_rows('Detail24504Export.lean'),
                 lean_rows('Detail35252Export.lean'))


def from_bundles(directory, needs, output, tracker):
    from atlas_ledger import receive
    exports = receive(directory, needs)

    def read(script, *args):
        return parse_export(exports.pop((script, *args)))

    write_progress(output, tracker, read)
    if exports:
        raise ValueError(f'Unused Atlas commands {list(exports)}')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,help='new file for the 4,880-row crosswalk')
    parser.add_argument('--tracker',type=Path,help='new directory for the offline HTML and CSV files including proof status and the path explorers')
    parser.add_argument('--bundles', type=Path, help='verified same-run data, requires --tracker and ATLAS_NEEDS')
    args=parser.parse_args()
    if args.bundles:
        if not args.tracker:
            parser.error('--bundles requires --tracker')
        from_bundles(args.bundles, json.loads(os.environ['ATLAS_NEEDS']), args.output, args.tracker)
    else:
        # Keep the direct reference path. Short16.Emit is an exporter prerequisite.
        run(HERE,'lake','build','Cohort','Frontier.Export','Frontier.Windows','ScheduleSeventyTwo','Sample437','GainFinish','Ten.Entry','Short2500','Short2500Wide','Short2000','SwitchJoin','Short1600','Short1300','ShortMillion','Short700','Short508','Sample264','Short350','Short19','Short19.Rigid','Short18','Short18.Rigid','Short16','Short16.Rigid','Short30','Short30.Rigid','Sample154','Short25.Rigid','WrapCases','Short26','Short26.Rigid','Short38','LRPowers','Short62','Short62.Emit','LastFailure','SingleRight','Thirteen','Pair259','Twelve','Eleven','Frontier576.Payload','Short16.Emit')
        write_progress(args.output, args.tracker, lean_rows)
