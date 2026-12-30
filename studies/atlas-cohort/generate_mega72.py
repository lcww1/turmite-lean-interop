"""Continue the verified walk using adaptive checkpoints and compact the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack, compact_module
from generate_mega40 import Adaptive
from generate_mega64 import MEGA64, checkpoints as prior
from generate_octa import BITS, FACES, proposals, tiles
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA72 = Adaptive(
    name='Mega72', prior='Mega64', start=MEGA64.stop, stop=75_497_472, step=1024, block=16_384,
    initial=MEGA64.boxes[-1], compact=(-299,-264,544,528),
    exits=(68950474, 69948928, 74379017),
    landings=((-71,-249,2),(-14,248,0),(-297,-20,3)),
    margins=((0,0,1,0),(0,0,0,1),(1,0,0,0)),
    split=(67245056, 68967424, 69060608, 69732352, 70246400, 70959104, 71153664, 71190528,
           71773184, 71777280, 71854080, 72436736, 73427968, 73588736, 73775104,
           74576896, 75117568, 75229184, 75275264),
    quarter=(67210240, 68136960, 69562368, 71609344, 72722432, 73847808, 74534912, 74550272,
           74646528, 74779648, 75015168, 75457536),
)


def pack(box,board):
    if box==MEGA72.compact:
        return tiles(box,unpack(board,MEGA72.initial))
    return rekey(box,board,MEGA72)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA72.start]
    return Checkpoints((pose,unpack(board,MEGA64.initial)),MEGA72)


def generated(saved=None):
    for path,text in proposals(MEGA72,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text,MEGA72) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
