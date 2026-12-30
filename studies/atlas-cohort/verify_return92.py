"""Audit the unequal-drift conditional theorem and its independent numerical inputs."""
import argparse
import re

from generate_return92 import CASE, generate
from verify_frontier import HERE, run, check_axioms
from verify_gap_blank import numerical
from verify_marked196 import expand, previous, exports


def independent():
    data, marks = generate()
    if (HERE/'Return92/Data.lean').read_text() != data:
        raise ValueError('Changed local entrance')
    src = (HERE/'Return92/Solver.lean').read_text()
    found = src.split('def marks : List Cell := ',1)[1].split(']',1)[0]+']'
    if re.sub(r'\s', '', found) != str(marks).replace(' ', ''):
        raise ValueError('Changed extremal marks')
    table = expand('return92-bands.csv',200)
    previous(CASE[0],table)
    numerical((*CASE,table), set(table))


def check(fresh):
    run(HERE,'lake','build','Return92')
    names = ['recorded','arrival_iff','evidence','spectrum','primitive','starts','solver',
             'cover','checked','multiples','all','common','gaps','interrupted_iff','return92']
    tests = """
namespace AtlasFrontier.LastFailure.Return92
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
example : axis.d = (-4,-2) ∧ axis.u = 4 := by decide
example : axis.X (-292,-5) = 10 ∧ axis.Y (-292,-5) = 292 := by decide
example : Diagonal.Band.check ⟨93,183,[(0,4260)]⟩ axis marks plan 668 60 8 = false :=
  by decide +kernel
example : Diagonal.Band.check ⟨187,187,[(0,4736),(4816,4926)]⟩ axis
    (marks.take 8) plan 668 60 8 = false := by decide +kernel
end AtlasFrontier.LastFailure.Return92
"""
    audit = ['AtlasFrontier.LastFailure.Return92.'+s for s in names]
    audit += ['AtlasFrontier.LastFailure.Diagonal.'+s for s in
              ['dx','dy','between','closed','peakX','troughY','Solver.table']]
    check_axioms(HERE,['Return92'],audit,tests)
    exports('Return92',[('Bands','bands')])
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Return92')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument('--numerical',action='store_true')
    args = parser.parse_args()
    check(args.fresh)
    if args.numerical:
        independent()
