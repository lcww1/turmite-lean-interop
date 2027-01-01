"""Generate both blank replays for the first length-filtered comparisons."""
import argparse
from pathlib import Path

import generate_grouped as replay

HERE = Path(__file__).resolve().parent
OUT = HERE / 'ByLength'
# Frame, positional onset, first departure hull and number of hull runs.
CASES = {
    22280: ((-152, -281, 345, 459), 5359046, (82, -281, 91, 81), 168),
    780: ((-279, -273, 464, 436), 5674586, (-279, -97, 26, 16), 16),
}
# Select the minimum witness so it also supports all fixed-site comparisons.
SINGLETONS = {22280: (33, -136), 780: (5, -94)}
RULES = {22280: 'LLLRRRLLRRRLRLRR', 780: 'LRLRLRRLLRLLLRRR'}


def sources(p):
    """Use the grouped replay format and distinct concrete module names."""
    tables = [(replay.RULES, RULES), (replay.CASES, CASES), (replay.SINGLETONS, SINGLETONS)]
    if any(p in target for target, _ in tables):
        raise ValueError('Existing grouped replay configuration')
    try:
        for target, source in tables:
            target[p] = source[p]
        for name, body in replay.sources(p):
            body = body.replace('generate_grouped.py', 'generate_by_length.py')
            body = body.replace('import Grouped.', 'import ByLength.')
            body = body.replace('AtlasFrontier.Grouped.', 'AtlasFrontier.ByLength.')
            yield name, body
    finally:
        for target, _ in tables:
            target.pop(p, None)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('periods', nargs='*', type=int, choices=list(CASES))
    parser.add_argument('--check', action='store_true', help='compare with the generated sources')
    args = parser.parse_args()
    if not args.check:
        OUT.mkdir(exist_ok=True)
    for p in args.periods or CASES:
        count = 0
        for name, text in sources(p):
            target = OUT / (name + '.lean')
            if not target.exists() or target.read_bytes() != text.encode():
                if args.check:
                    raise ValueError(f'Generated source differs: {target}')
                target.write_text(text)
            count += 1
        print(f'{RULES[p]}: {count} Lean modules')
