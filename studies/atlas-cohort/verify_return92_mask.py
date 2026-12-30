"""Check the staircase certificate and terminal fragment for the conditional return."""
import argparse

from generate_return92_mask import make
from verify_frontier import HERE, check_axioms, run


def check(fresh):
    run(HERE,'lake','build','Return92.Terminal')
    tests = """
namespace AtlasFrontier.LastFailure.Return92
open TurmiteInterop.SparseReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def flipDigit (z : TurmiteInterop.Cell) : Snapshot :=
  { endpoint with board := put frame endpoint.board z (read frame endpoint.board z ^^^ 1) }
example : GainOnly.accepts start tests (flipDigit (-288,169)) = false := by decide +kernel
example : GainOnly.accepts start tests (flipDigit (-316,-229)) = false := by decide +kernel
example : GainOnly.accepts start tests
    { endpoint with board := put frame endpoint.board (-316,-229) 0 } = false := by decide +kernel
example : GainOnly.accepts start tests (flipDigit (-316,-228)) = false := by decide +kernel
example : GainOnly.accepts start tests (flipDigit (-316,-230)) = true := by decide +kernel
example : remote tests.tail = false := by decide +kernel
example : upper tests.dropLast = false := by decide +kernel
end AtlasFrontier.LastFailure.Return92
"""
    names = ['remote_layout','counts','frontier','upper_layout','masked','terminal',
             'passed','from_cut','from_cut_return92']
    check_axioms(HERE,['Return92.Terminal'],
                 ['AtlasFrontier.LastFailure.Return92.'+name for name in names],tests)
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Return92.Terminal')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    parser.add_argument('--numerical',action='store_true')
    args = parser.parse_args()
    check(args.fresh)
    if args.numerical and make() != (HERE/'Return92/Tape.lean').read_text():
        raise ValueError('Changed terminal fragment or masked test')
