"""Regenerate and kernel-check the patch suffix, transfer and prefix."""
import argparse
import re

from generate_moving import prefix as moving_prefix
from generate_patch import HERE, LENGTHS, START, STEP, WORD, generated
from verify_sparse import ROOT, check_axioms, run


def sources():
    for path, text in ((HERE/'Moving'/f'{WORD}.lean', moving_prefix()), *generated()):
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    for f in (ROOT/'TurmiteInterop/PatchReplay.lean', HERE/'Patch.lean',
              *(HERE/'Patch').rglob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Reproduced the moving prefix and all patch literals.', flush=True)


def audit():
    targets = {
        'TurmiteInterop.PatchReplay':
            'check_iff certify lookup_unlisted read_unlisted ink_unlisted valid_iff '
            'mem_iff unique chain_sound',
        'AtlasFrontier.Patch': 'read_transfer decode_transfer lift_segment',
        'AtlasFrontier.Patch.Tests':
            'deletion preserved reject_off_path_and_stale reject_redundancy reject_omission_and_pose',
        'AtlasFrontier.Moving.'+WORD: 'replay',
        'AtlasFrontier.Patch.'+WORD: 'replay endpoint resume'+''.join(
            ' part'+str(t) for t in range(START, max(LENGTHS)+1, STEP)),
    }
    names = [ns+'.'+item for ns, theorems in targets.items() for item in theorems.split()]
    check_axioms(HERE, ['Patch'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='replay the complete proof closure')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake', 'build', 'Patch')
    audit()
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Patch')
        print('Fresh replay passed.')
