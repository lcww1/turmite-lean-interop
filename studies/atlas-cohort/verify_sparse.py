"""Regenerate, kernel-check and audit both complete tiled walks."""
import argparse
import re
import sys

from generate_segments import EXAMPLES, HERE, generated as dense_sources
from generate_sparse import generated as sparse_sources

ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from audit import check_axioms, run


def sources():
    """Regenerate in memory only, comparing both encodings with checked-in inputs."""
    for path, text in (*dense_sources(), *sparse_sources()):
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    for f in (ROOT/'TurmiteInterop/SparseReplay.lean', HERE/'Sparse.lean',
              *(HERE/'Sparse').rglob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Matched every tiled input to the dense clock, pose, frame and tape.', flush=True)


def audit():
    targets = {
        'TurmiteInterop.SparseReplay':
            'Board.address_inj Board.lookup_empty Board.lookup_write Board.write_pruned '
            'Board.ext_lookup Board.write_restore '
            'separate read_put start advance_sound advance_pruned run_sound run_pruned '
            'certify chain_sound Segment.append Segment.from_blank Segment.resume',
        'AtlasFrontier': 'Window.sparse_report Window.sparse_entry Evidence.of_sparse',
        'AtlasFrontier.Sparse.LR': 'reject_tile reject_overflow',
        'AtlasFrontier.Sparse.LLLLLLRRLRL': 'reject_modified_checkpoint complete_chain',
    }
    for word, clock, _, _, _, step in EXAMPLES:
        namespace = 'AtlasFrontier.Sparse.'+word
        targets[namespace] += ' replay match_panel entry classified result same_state'
        targets[namespace] += ''.join(' part'+str(t) for t in [*range(step, clock, step), clock])
    names = [ns+'.'+item for ns, theorems in targets.items() for item in theorems.split()]
    check_axioms(HERE, ['Sparse'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='replay the complete proof closure')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake', 'build', 'Sparse')
    audit()
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Sparse')
        print('Fresh replay passed.')
