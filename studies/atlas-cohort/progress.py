"""Join the pinned survey to each study's export. This crosswalk is computational."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess

from verify_frontier import HERE, FRONTIER, SURVEY, run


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
    checked = {}
    for priority,label,script,args in [
        (2,'Prefix census','Export.lean',[]),
        (3,'Frontier pilot and rigid subgroup','FrontierExport.lean',[]),
        (3,'Short frontier','ShortExport.lean',[]),
        (4,'Rigid control','Export.lean',['--control']),
        (4,'Segmented replay','ShortExport.lean',['--complete'])]:
        for r in lean_rows(script,*args):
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
        prefix = 256 if label=='Short frontier' else ''
        rows.append(dict(r,priority=priority,study=label,blank_status=status,
                         numerical_entry='matched' if label and priority==3 else '',
                         segmented_clock=clock if label=='Segmented replay' else '',
                         entrance_clock=clock if priority==3 else '',
                         checked_prefix=prefix,
                         remaining_moves=int(clock)-prefix if prefix else ''))
    return rows


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,help='new file for the 4,880-row crosswalk')
    args=parser.parse_args()
    run(HERE,'lake','build','Cohort','Frontier.Export','Frontier.Windows','ShortFrontier.Checked')
    rows=ledger()
    with args.output.open('x') as out:
        writer=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
