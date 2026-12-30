"""Propose the blank prefix and the period used by the multiplier proof."""
from generate_wrap_cases import prefix, terminal

WORD = 'LLLLLLRRLRRR'
FRAME = (560146,-112,-92,192,176)
CLOCKS = (560150,98,1,1,73)


def files():
    opts = dict(frame=FRAME,family='GapWalk',generator='generate_return60.py')
    yield from prefix(WORD,**opts)
    yield terminal(WORD,study='GapReturn60',data=CLOCKS,minimum=3,**opts)


if __name__=='__main__':
    for dest,code in files():
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists() or code!=dest.read_text():
            dest.write_text(code)
