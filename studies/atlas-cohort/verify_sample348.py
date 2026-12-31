"""Compare the entire interactive sample with the theorem-bearing Lean list."""
from argparse import ArgumentParser
from pathlib import Path
import csv
import io
import subprocess

from verify_frontier import HERE,check_axioms,run
from explore_1300 import build


def verify(output=None, fresh=False):
    run(HERE,'lake','build','Short1300')
    check_axioms(HERE,['Short1300'],['AtlasFrontier.Short1300.'+name for name in
                                     ('extended','extrema','stages','visits','passing','interrupted','both')])
    data = run(HERE,'lake','env','lean','--run','Sample348Export.lean',stdout=subprocess.PIPE).stdout
    records = list(csv.DictReader(io.StringIO(data)))
    page = build()
    start = page.index('rule,trace,primitive,period,')
    displayed = list(csv.DictReader(io.StringIO(page[start:page.index('</script>',start)])))
    if len(records)!=348 or len({r['rule'] for r in records})!=348 or records!=displayed:
        for i,(r,q) in enumerate(zip(records,displayed)):
            if r!=q:
                raise ValueError((i,r,q))
        raise ValueError('Unexpected or repeated rows')
    if output:
        output.write_text(page,encoding='utf-8')
    print('All 348 rows and fields match the Lean export.')
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Short1300')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,help='write the offline reader')
    p.add_argument('--fresh',action='store_true',help='replay the full import closure')
    args=p.parse_args()
    verify(args.output,args.fresh)
