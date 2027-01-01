"""Check the all-lag peak, the 4,342 literal disagreements and optional histories."""
import argparse
from collections import Counter
import csv
import subprocess

from five import HERE, check, data, receipt
from generate_five import generate
from verify_frontier import check_axioms, run


def compare(d,output):
    expected = []
    for m,first,gaps in d['rows']:
        expected.append(('first',m,first))
        expected.extend(('gap',m,a,b) for a,b in gaps)
    expected.extend(('mark',*z) for z in d['marks'])
    for i,m,w,e,s,n,*digits,hits in d['tests']:
        expected.append(('peak',i,m,e,*digits))
        expected.extend(('hit',i,m,*h) for h in hits)
    actual = [(tag,*map(int,r)) for tag,*r in csv.reader(output.splitlines())]
    check(len(expected)==4568 and Counter(actual)==Counter(expected),'Lean/Python disagreement')
    check((HERE/'peaks-five.csv').read_text()==receipt(d),'peaks-five.csv')
    print('Matched the first 31 schedules, 18 marks, 160 tests and all 4,342 symbol pairs.')


def components(history):
    core = 'Entrance Table Schedule Count Starts Corners Witness Ray Changes Third Literal Census Rows'
    if history:
        core += ' Departures Prefix Paint'
    return ['Five.'+n for n in core.split()]


def replay(history):
    leaves = components(history)
    if history:
        leaves.extend('Five.Batch'+str(i) for i in range(28))
        check(set(leaves)=={'Five.'+p.stem for p in (HERE/'Five').glob('*.lean')},'replay list')
    for mod in leaves:
        output=run(HERE,'lake','env','leanchecker','--verbose',mod,stdout=subprocess.PIPE).stdout
        check(output.splitlines()==['replaying '+mod],output[:200])
        print(output,end='',flush=True)
    output=run(HERE,'lake','env','lean','ReplayFive.lean',stdout=subprocess.PIPE).stdout
    check(output.splitlines()==['replayed Five'],output[:200])
    print(output,end='')


def proofs(history=False):
    targets = ['Five.Rows']
    if history:
        targets.append('Five.Paint')
        for name,text in generate():
            check((HERE/'Five'/(name+'.lean')).read_bytes()==text.encode(),name)
    run(HERE,'lake','build',*targets)
    names = ('exterior walk solver verified certificate interval_bounds multiples fixed schedule interrupted_at '
             'in_range listed interruptions ended distinct peak_checked maximum totals all_multiples first '
             'first_bounds at_peak edges_at box_edges ink empty_ray shared samples ray columns transverse '
             'changing corner_free two_changes south smaller common_iff obstruction peak exact_lags '
             'in_region unique_region unique_clashes enumerates census numbers empty_later sizes volume '
             'copy_one adjacent')
    if history:
        names += ' History.join portion blank before paint ' + ' '.join(f'batch{i}' for i in range(28))
    audit = ['AtlasFrontier.Five.'+n for n in names.split()]
    audit.extend('AtlasFrontier.LastFailure.Diagonal.Tail.'+n for n in ('corner_changes','one_zero','literal'))
    check_axioms(HERE,targets,audit)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--history',action='store_true',help='include the optional 885 departure checks')
    p.add_argument('--replay',action='store_true',help='recheck the new modules against their imports')
    args = p.parse_args()
    proofs(args.history)
    compare(data(),run(HERE,'lake','env','lean','--run','FiveExport.lean',stdout=subprocess.PIPE).stdout)
    if args.replay:
        replay(args.history)
