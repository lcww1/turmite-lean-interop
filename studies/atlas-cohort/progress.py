"""Join the pinned survey to each study's export. This crosswalk is computational."""
import argparse
from collections import Counter
import csv
from io import StringIO
from pathlib import Path
import subprocess

from verify_frontier import HERE, FRONTIER, SURVEY, check_receipt, run


def lean_rows(script, *args):
    output = run(HERE,'lake','env','lean','--run',script,*args,stdout=subprocess.PIPE).stdout
    return list(csv.DictReader(StringIO(output)))


def ledger():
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
    }
    checked = {}
    for priority,label,script,args in [
        (2,'Prefix census','Export.lean',[]),
        (3,'Frontier pilot and rigid subgroup','FrontierExport.lean',[]),
        (3,'Short frontier','ShortExport.lean',[]),
        (3,'Frontier through 256','Frontier256Export.lean',[]),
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
    rows = []
    for r in source:
        w = r['rule']
        fallback = (3 if w in frontier else 4,'','')
        priority,label,clock = checked.get(w,fallback)
        status = 'survey only'
        if label:
            status = 'conditional on entrance' if priority==3 else 'proved from blank'
        prefix = 256 if label in ('Short frontier','Frontier through 256') else ''
        rows.append(dict(r,priority=priority,study=label,blank_status=status,
                         numerical_entry='matched' if label and priority==3 else '',
                         segmented_clock=clock if label=='Segmented replay' else '',
                         entrance_clock=clock if priority==3 else '',
                         checked_prefix=prefix,
                         remaining_moves=int(clock)-prefix if prefix else ''))
    expected = {
        (2,'proved from blank','flexible'): 3171,
        (3,'conditional on entrance','flexible'): 298,
        (3,'conditional on entrance','rigid'): 19,
        (3,'survey only','flexible'): 569,
        (4,'proved from blank','flexible'): 1,
        (4,'proved from blank','rigid'): 2,
        (4,'survey only','flexible'): 808,
        (4,'survey only','rigid'): 12,
    }
    if Counter((r['priority'], r['blank_status'], r['outcome']) for r in rows) != expected:
        raise ValueError('Unexpected breakdown by priority, proof status and outcome')
    if sum(r['checked_prefix'] or 0 for r in rows) != 76032:
        raise ValueError('Unexpected number of certified prefix moves')
    return rows


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,help='new file for the 4,880-row crosswalk')
    args=parser.parse_args()
    run(HERE,'lake','build','Cohort','Frontier.Export','Frontier.Windows','Frontier256.Checked')
    rows=ledger()
    with args.output.open('x') as out:
        writer=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
