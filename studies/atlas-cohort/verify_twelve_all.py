"""Audit the unrestricted onset theorem and the separate turn comparison."""
import argparse

from verify_frontier import HERE, check_axioms, run

if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fresh', action='store_true', help='replay TwelveAll and all imports')
    args = cli.parse_args()
    run(HERE,'lake','build','TwelveAll')
    names = ['AtlasFrontier.onset_bound','AtlasFrontier.iterated_drift']
    names.extend('AtlasFrontier.Verified.LLLLLRRLLRLL.'+n for n in (
        'turns_iff','turn_lags','multiples','any_position','any_pose','any_turn',
        'any_event','any_rectangle','four_onsets_any_lag','valid_read','northeast','fixed_box'))
    check_axioms(HERE,['TwelveAll'],names)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','TwelveAll')
