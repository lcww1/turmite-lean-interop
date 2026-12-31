"""Generate the first 64 complete physical blocks from blank for the period-172 study."""
from generate_wrap_cases import prefix

WORD = 'LLRRRLLLLLLRRLRL'
STOP = 1 << 20
FRAME = (STOP, -80, -96, 160, 176)


def sources():
    yield from prefix(WORD, frame=FRAME, family='Pilot172', generator='generate_pilot172.py')


if __name__ == '__main__':
    for path, source in sources():
        path.parent.mkdir(exist_ok=True, parents=True)
        if not path.exists() or path.read_text() != source:
            path.write_text(source)
