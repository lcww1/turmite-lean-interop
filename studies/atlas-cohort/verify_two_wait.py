"""Check the conditional result and compare its windows with the cover table."""
import argparse
from generate_two_wait import data, DEST
from scan_waits import require, read
from verify_frontier import HERE, run, check_axioms


def audit():
    names = ('evidence spectrum base_schedule any_lag primitive solver wait_check small_check '
             'bookends small large near dominates sides hit narrow blank_partner phases rays keep '
             'exclude waits interrupted shared removal middle exact_in_interval count proposed')
    base = 'AtlasFrontier.LastFailure.'
    check_axioms(HERE,['TwoWait'],[base+'Diagonal.Band.window_iff']+
                 [base+'TwoWait.'+n for n in names.split()])
    expected = [(5060,5310,'12 13 14'),(5320,5430,'11 12 13 14')]
    pairs = [r for r in read('wait-covers.csv') if r['minimum']=='2']
    require([(int(r['lo']),int(r['stop']),r['interrupted']) for r in pairs]==expected,pairs)
    require(all(r['rule']=='LRLRLRRLRRRLLRL' and r['shared']=='469:198 470:198'
                and r['first_wait']=='15' and r['cover']=='22 23' for r in pairs),pairs)
    print('Matched both windows and both shared cells.')


def replay():
    for name in ['GapBlank.Window','TwoWait.Data','TwoWait.Entrance','TwoWait.Tests',
                 'TwoWait.Edges','TwoWait.Rays','TwoWait.Middle','TwoWait']:
        script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
        run(HERE,'lake','env','lean','--stdin',input=script)
        print('Replayed',name,flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',action='store_true',help='also regenerate the numerical entrance')
    parser.add_argument('--replay',action='store_true',help='also replay the new proofs against their imports')
    args = parser.parse_args()
    run(HERE,'lake','build','TwoWait')
    if args.input:
        require(data().encode()==DEST.read_bytes(),'numerical entrance')
    audit()
    if args.replay:
        replay()
