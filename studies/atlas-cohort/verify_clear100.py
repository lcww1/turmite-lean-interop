"""Check the reusable corner theorem and the exact clearance result."""
import argparse

from verify_sparse import HERE, check_axioms, run


def verify(conditional=False):
    modules = ['TurmiteInterop.Corner', 'Clear100.Corner', 'Clear100.Sharp']
    corner = 'TurmiteInterop.Itinerary.Corner.'
    root = 'AtlasFrontier.Clear100.'
    names = [corner+n for n in ('axis_at','forced','Closed.untouched','Closed.hit_iff')]
    names.extend(root+n for n in (
        'southwest mixed checked blank_field stop repeat_cell inside earlier twice moved_eq '
        'stable translated_block forward later separation_iff clear_iff sharp from_cut').split())
    if not conditional:
        modules.append('Clear100')
        names.extend(root+n for n in ('last_overlap','earliest','visits','late'))
    run(HERE,'lake','build',modules[-1])
    check_axioms(HERE,[modules[-1]],names)
    run(HERE,'lake','env','leanchecker','--verbose',*modules)
    print(f'Checked {len(names)} clearance declarations and replayed {len(modules)} modules.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--conditional',action='store_true',
                        help='check the proofs up to the terminal checkpoint hypothesis')
    verify(parser.parse_args().conditional)
