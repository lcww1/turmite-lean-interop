"""Audit the last shared site, including its permanent erasure on departure 16."""
import argparse

from verify_sparse import HERE, check_axioms, run


def verify(conditional=False):
    modules = ['LastFailure.Erasure']
    names = 'sw empty visits clean since forever disappears'.split()
    if not conditional:
        modules.append('LastFailure.Vanishing')
        names.append('final_site')
    run(HERE, 'lake', 'build', modules[-1])
    check_axioms(HERE, [modules[-1]], ['AtlasFrontier.Erasure.'+n for n in names])
    run(HERE, 'lake', 'env', 'leanchecker', '--verbose', *modules)
    print(f'Checked {len(names)} erasure declarations and replayed {len(modules)} modules.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--conditional',action='store_true',
                        help='assume the first 102,367,232 moves')
    verify(parser.parse_args().conditional)
