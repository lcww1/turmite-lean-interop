"""Check the blank certificate, the schedule and every interrupted comparison."""
import argparse
import re
import subprocess
from ten import HERE, WORD, data, physical, require, split
from verify_frontier import run, check_axioms
from generate_ten_census import source


def audit():
    names = ('checked verified certificate interval_bounds in_range listed ended distinct peak_checked '
             'maximum totals exterior solver multiples fixed schedule interrupted_at interruptions '
             'all_multiples first first_bounds at_peak mem_triangle unique_triangle columns unique_pairs '
             'mem_pairs after_frame axes literal intersect_iff separation distinct_sites Slice.correct '
             'verified_census coverage locate volumes no_cell four_windows same_window first_three '
             'two_changes later_two peak_groups fifth countdown shared_windows unequal_iff common_iff '
             'missing equal_windows peak_site sum_offsets literal_total empty_total volume_at_peak '
             'clocks meaning exact_pairs no_witness_iff contrast peak_iff all_780 original_box no_later_copies lag_iff overlap '
             'missing_exactly distinct_shared overlap_total singleton_total depth_check depth peak_read waiting_checked contained waiting_clash every_failure_iff peak_unbounded waits_change turn_clock waits_change_any waiting_only disjoint_waits final_waits all_failures no_cell_count').split()
    names += [f'checked{i}' for i in range(18)]
    for path in sorted((HERE/'Ten').glob('*.lean')):
        if path.stem.startswith('Period172') and not path.stem.startswith(('Period172Data','Period172Early')) or path.stem==WORD:
            names.extend(WORD+'.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M))
    require(len(names)==len(set(names)) and len(names)==9535, 'incomplete axiom audit')
    terms = ['AtlasFrontier.Ten.'+n for n in names+['entry']]
    terms.extend('AtlasFrontier.LastFailure.Diagonal.Tail.'+n for n in ['literal','physical'])
    check_axioms(HERE,['Ten','Ten.Entry'],terms)
    print(f'Checked {len(terms):,} declarations.')


def replay(full):
    # Keep the working set small. With --replay only the 74 large segment
    # bundles and their 16 checkpoint modules use the existing Lake build.
    modules=['GapTypes.Literal']+['Ten.'+p.stem for p in sorted((HERE/'Ten').glob('*.lean'))
        if full or not p.stem.startswith(('Period172Early','Period172Data','Period172Part'))]+['Ten']
    for name in modules:
        script=f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
        run(HERE,'lake','env','lean','--stdin',input=script)
        print('replayed',name,flush=True)


def check():
    require((HERE/'Ten/Census.lean').read_bytes()==source().encode(), 'census proposal')
    output=run(HERE,'lake','env','lean','--run','TenExport.lean',stdout=subprocess.PIPE).stdout
    for name,value in split(output).items():
        require((HERE/name).read_bytes()==value.encode(),name)
    print('Matched all 72 spans and 7,793 representative comparisons.')
    physical(data())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--replay',action='store_true',help='recheck the analysis and joins against compiled segments')
    p.add_argument('--replay-all',action='store_true',help='also recheck the 9.62 million replay steps')
    args=p.parse_args()
    run(HERE,'lake','build','Ten','Ten.Entry')
    audit()
    check()
    if args.replay or args.replay_all:
        replay(args.replay_all)
