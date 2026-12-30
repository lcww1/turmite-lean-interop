"""Extend the verified 512-step control to 2^25. The final frame is already minimal."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack
from generate_mega24 import MEGA24, checkpoints as prior
from generate_octa import BITS, FACES, Plan, module, proposals
from generate_sparse import trie

MEGA32 = Plan(
    name='Mega32', prior='Mega24', start=MEGA24.stop, stop=33_554_432, step=512, block=16_384,
    initial=MEGA24.boxes[-1], compact=(-216,-200,416,400),
    exits=(28_330_788,30_112_457,30_600_150,31_363_303),
    landings=((-22,184,0),(-201,42,3),(-11,-185,2),(184,-9,1)),
    margins=((0,0,0,1),(1,0,0,0),(0,0,1,0),(0,1,0,0)),
)


def pack(box,board):
    return rekey(box,board,MEGA32)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA32.start]
    return Checkpoints((pose,unpack(board,MEGA24.initial)),MEGA32)


def generated(saved=None):
    if MEGA32.boxes[-1] != MEGA32.compact:
        raise ValueError('Expected the final frame to be minimal')
    for path,text in proposals(MEGA32,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        if path.name=='Compact.lean':
            text = module(MEGA32,['Mega32.Shared'],'''def tight : Replay.Frame := grid
def reduced : Snapshot := at33554432

theorem same_state : decode grid at33554432 = decode tight reduced := rfl
''','The final aligned frame needs no reduction. See Mega32 for the minimality proof.')
        yield path,text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
