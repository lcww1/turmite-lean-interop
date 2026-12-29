"""Rebuild the moving verifier, both controls and the 4096-step prefix."""
import argparse
import re

from generate_moving import EXAMPLES, HERE, LENGTHS, STEP, WORD, generated
from verify_sparse import ROOT, check_axioms, run, sources as check_controls


def sources():
    check_controls()
    for path, text in generated():
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    for f in (ROOT/'TurmiteInterop/MovingReplay.lean', HERE/'Moving.lean',
              *(HERE/'Moving').rglob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Regenerated moving proofs, including the lifted dense prefix.', flush=True)


def audit():
    targets = {
        'TurmiteInterop.MovingReplay':
            'overwrite Cache.load_read Cache.load_write advance_eq loop_eq run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'of_tile Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier.Moving.Tests': 'revisit reject_corruption edge_and_overflow',
        'AtlasFrontier.Short': 'Seed.proof Through256.seed'+WORD,
        'AtlasFrontier.Moving.'+WORD: 'replay endpoint resume'+''.join(
            ' part'+str(t) for t in range(STEP, max(LENGTHS)+1, STEP)),
    }
    for word, clock, _, _, _, step in EXAMPLES:
        targets['AtlasFrontier.Moving.'+word] = 'replay entry classified result same_state'+''.join(
            ' part'+str(t) for t in [*range(step, clock, step), clock])
    names = [ns+'.'+item for ns, theorems in targets.items() for item in theorems.split()]
    check_axioms(HERE, ['Moving'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='replay the complete proof closure')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake', 'build', 'Moving')
    audit()
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Moving')
        print('Fresh replay passed.')
