"""Continue the verified walk using adaptive checkpoints and compact the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack, compact_module
from generate_mega40 import Adaptive
from generate_mega72 import MEGA72, checkpoints as prior
from generate_octa import BITS, FACES, proposals, tiles
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA80 = Adaptive(
    name='Mega80', prior='Mega72', start=MEGA72.stop, stop=83_886_080, step=1024, block=16_384,
    initial=MEGA72.boxes[-1], compact=(-301,-264,560,544),
    exits=(75583499, 76135608),
    landings=((248,103,1),(-52,264,0)),
    margins=((0,1,0,0),(0,0,0,1)),
    split=(75538432, 75702272, 75735040, 75845632, 76145664, 76606464, 77175808, 77808640,
           77993984, 78139392, 78447616, 78515200, 78565376, 79202304, 79684608,
           80193536, 80541696, 80620544, 80956416, 81112064, 81482752, 81575936,
           82198528, 82638848, 83164160, 83564544, 83809280, 83810304),
    quarter=(75671552, 77526016, 77631488, 78374912, 79577088, 79585280, 79956992, 80734208,
           81135616, 81412096, 81689600, 82716672, 82984960, 83108864),
)


def pack(box,board):
    if box==MEGA80.compact:
        return tiles(box,unpack(board,MEGA80.initial))
    return rekey(box,board,MEGA80)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA80.start]
    return Checkpoints((pose,unpack(board,MEGA72.initial)),MEGA80)


def generated(saved=None):
    for path,text in proposals(MEGA80,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text,MEGA80) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
