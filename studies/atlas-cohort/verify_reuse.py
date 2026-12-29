"""Reproduce and audit the shared checkpoints and their imported prefix."""
import argparse
import re

from generate_reuse import (BITS, BOX, HERE, START, STEP, STOP, WORD,
                            checkpoints, generated, proof, snapshot, tiles)
from verify_patch import sources as prefix_sources
from verify_sparse import check_axioms, run


def sources():
    """Check generated Lean and independently count the required packed values."""
    prefix_sources()
    for path, text in generated():
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    for path in (HERE/'Reuse.lean', *(HERE/'Reuse').rglob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Check source '+str(path))

    saved = checkpoints()
    suffix = {t: s for t, s in saved.items() if t > START}
    if list(suffix) != list(range(START+STEP, STOP+1, STEP)):
        raise ValueError('Changed continuation stride')
    body, shared_bytes = proof(saved, START, '(ant band)')
    inherited = set(tiles(saved[START][1]).values())
    values = [v for _, tape in suffix.values() for v in tiles(tape).values()]
    literals = [int(s, 16) for s in re.findall(r'\b0x[0-9a-f]+', body) if int(s, 16)]
    if sorted(literals) != sorted(set(values) - inherited):
        raise ValueError('Every new nonzero tile value must be written once')
    full_bytes = sum(len(snapshot(BOX, BITS, *s, True).encode()) for s in suffix.values())
    if shared_bytes >= full_bytes:
        raise ValueError('No saving over full checkpoint expressions')
    print(f'Checked {len(suffix)} complete checkpoints with {len(values)} occupied tile slots, '
          f'{len(literals)} new literals and {len(inherited.intersection(values))} inherited values.',
          flush=True)
    print(f'Shared data expressions occupy {shared_bytes} bytes versus {full_bytes} '
          'for independent literals, excluding declaration and proof text.', flush=True)


def audit():
    targets = {
        'TurmiteInterop.MovingReplay': 'run_eq check_eq certify',
        'TurmiteInterop.SparseReplay': 'Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier.Patch.'+WORD: 'replay endpoint',
        'AtlasFrontier.Reuse.Tests': 'inherited_and_changed reject_modified_tiles reject_pose',
        'AtlasFrontier.Reuse.'+WORD: 'continuation replay endpoint resume'+''.join(
            ' part'+str(t) for t in range(START, STOP+1, STEP)),
    }
    names = [ns+'.'+item for ns, theorems in targets.items() for item in theorems.split()]
    check_axioms(HERE, ['Reuse'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='replay the complete proof closure')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake', 'build', 'Reuse')
    audit()
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Reuse')
        print('Fresh replay passed.')
