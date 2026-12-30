"""Audit the extended schedule separately from the long certificate itself."""
from verify_frontier import HERE, check_axioms, run


if __name__=='__main__':
    run(HERE,'lake','build','Control56')
    names = ['exact_schedule','paired','exact_plans','horizons','scheduled_bounds',
             'resume_plan','compact_resume','scheduled_control']
    check_axioms(HERE,['Control56'],['AtlasFrontier.Short.Control56.'+n for n in names])
    run(HERE,'lake','env','leanchecker','--verbose','Control56')
