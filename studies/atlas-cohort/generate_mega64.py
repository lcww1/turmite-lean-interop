"""Continue the verified walk using adaptive checkpoints and compact the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack, compact_module
from generate_mega40 import Adaptive
from generate_mega56 import MEGA56, checkpoints as prior
from generate_octa import BITS, FACES, proposals, tiles
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA64 = Adaptive(
    name='Mega64', prior='Mega56', start=MEGA56.stop, stop=67_108_864, step=1024, block=16_384,
    initial=MEGA56.boxes[-1], compact=(-285,-248,528,496),
    exits=(62973989, 66004867),
    landings=((-281,-64,3),(232,95,1)),
    margins=((1,0,0,0),(0,1,0,0)),
    split=(59136000, 59829248, 61112320, 61315072, 61410304, 63391744, 63400960, 63408128,
           63471616, 63480832, 63569920, 64015360, 64267264, 64282624, 64386048, 64824320,
           65327104, 65632256, 65646592, 66512896, 66772992, 66794496, 67003392,
           67004416),
    quarter=(61001728, 62742528, 63902720, 64290816, 64422912, 64653312, 64874496,
           65654784, 65765376, 65844224, 66802688, 66926592, 66969600, 67089408),
)


def pack(box,board):
    if box==MEGA64.compact:
        return tiles(box,unpack(board,MEGA64.initial))
    return rekey(box,board,MEGA64)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA64.start]
    return Checkpoints((pose,unpack(board,MEGA56.initial)),MEGA64)


def generated(saved=None):
    for path,text in proposals(MEGA64,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text,MEGA64) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
