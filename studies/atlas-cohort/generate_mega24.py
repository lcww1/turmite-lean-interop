"""Extend the 512-step control to 24 × 2^20 moves. Retile both axes at the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import MEGA16, checkpoints as prior, compact_module, unpack
from generate_octa import BITS, FACES, Plan, proposals, tiles
from generate_sparse import trie

MEGA24 = Plan(
    name='Mega24', prior='Mega16', start=MEGA16.stop, stop=25_165_824, step=512, block=16_384,
    initial=MEGA16.boxes[-1], compact=(-193,-170,368,352),
    exits=(17_084_446,18_930_233,19_879_167,20_611_688,23_236_170,24_534_847),
    landings=((-27,-153,2),(-185,-82,3),(152,-17,1),(46,168,0),(-15,-169,2),(168,99,1)),
    margins=((0,0,1,0),(1,0,0,0),(0,1,0,0),(0,0,0,1),(0,0,1,0),(0,1,0,0)),
)


def pack(box,board):
    # Only the smaller endpoint moves the 16 by 16 tile lattice.
    if box==MEGA24.compact:
        return tiles(box,unpack(board,MEGA24.initial))
    return rekey(box,board,MEGA24)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA24.start]
    return Checkpoints((pose,unpack(board,MEGA16.initial)),MEGA24)


def generated(saved=None):
    for path,text in proposals(MEGA24,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text,MEGA24) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
