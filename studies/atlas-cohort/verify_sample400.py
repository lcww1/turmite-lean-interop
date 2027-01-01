"""Compare the typed 400 walks with their proof exports and an optional reader."""
from argparse import ArgumentParser
from pathlib import Path
import csv
import io
import subprocess

from verify_frontier import HERE,check_axioms,run
from scan_spatial400 import sample


def compare(rows,page):
    """Permit later walks in the reader, check the exact order of the 400."""
    start = page.index('rule,trace,primitive,period,')
    displayed = list(csv.DictReader(io.StringIO(page[start:page.index('</script>',start)])))
    if len(displayed)!=len({r['rule'] for r in displayed}):
        raise ValueError('Repeated reader entry')
    selected = {r['rule'] for r in rows}
    if [r for r in displayed if r['rule'] in selected]!=rows:
        raise ValueError('The reader and the typed 400 differ')
    print('All 400 rows and fields match the reader. Additional rows',len(displayed)-len(rows))


def verify(reader=None,fresh=False):
    run(HERE,'lake','build','Short2500')
    check_axioms(HERE,['Short2500'],['AtlasFrontier.Short2500.'+name for name in
        ('extended','fresh_append','extrema','stages','visits','passing',
         'interrupted','three','spatial','no_three')])
    data = run(HERE,'lake','env','lean','--run','Sample400Export.lean',stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(io.StringIO(data)))
    if rows!=sample():
        raise ValueError('The exported 400 differ from the recorded walks')
    print('All 400 rows and fields match the Lean export.')
    if reader:
        compare(rows,reader.read_text(encoding='utf-8'))
    if fresh:
        run(HERE,'lake','env','leanchecker','--verbose','--fresh','Short2500')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--reader',type=Path,help='also check this offline reader')
    p.add_argument('--fresh',action='store_true',help='replay the full import closure')
    args=p.parse_args()
    verify(args.reader,args.fresh)
