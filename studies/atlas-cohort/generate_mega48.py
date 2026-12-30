"""Continue the verified walk using adaptive checkpoints and compact the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack, compact_module
from generate_mega40 import Adaptive, MEGA40, checkpoints as prior
from generate_octa import BITS, FACES, proposals, tiles
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA48 = Adaptive(
    name='Mega48', prior='Mega40', start=MEGA40.stop, stop=50_331_648, step=1024, block=16_384,
    initial=MEGA40.boxes[-1], compact=(-264,-224,480,448),
    exits=(42_387_201,45_744_242,48_122_856,48_223_425),
    landings=((-233,-78,3),(-71,-217,2),(-6,216,0),(-249,-56,3)),
    margins=((1,0,0,0),(0,0,1,0),(0,0,0,1),(1,0,0,0)),
    split=(42212352,42270720,42634240,42760192,43095040,43564032,43949056,44158976,
           44596224,45125632,45706240,45837312,45996032,46445568,46773248,46880768,
           47088640,48410624,48455680,48539648,49769472,49946624,50035712,50124800,
           50220032),
    quarter=(44179456,44390400,46754816,47397888,48035840,48775168),
)


def pack(box,board):
    if box==MEGA48.compact:
        return tiles(box,unpack(board,MEGA48.initial))
    return rekey(box,board,MEGA48)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA48.start]
    return Checkpoints((pose,unpack(board,MEGA40.initial)),MEGA48)


def generated(saved=None):
    for path,text in proposals(MEGA48,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text,MEGA48) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
