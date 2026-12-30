"""Continue the verified walk using adaptive checkpoints and compact the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack, compact_module
from generate_mega40 import Adaptive
from generate_mega48 import MEGA48, checkpoints as prior
from generate_octa import BITS, FACES, proposals, tiles
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA56 = Adaptive(
    name='Mega56', prior='Mega48', start=MEGA48.stop, stop=58_720_256, step=1024, block=16_384,
    initial=MEGA48.boxes[-1], compact=(-272,-233,496,480),
    exits=(52_291_443,54_368_293,56_552_920,58_203_194),
    landings=((216,-39,1),(-265,-60,3),(-36,232,0),(127,-233,2)),
    margins=((0,1,0,0),(1,0,0,0),(0,0,0,1),(0,0,1,0)),
    split=(50554880,50619392,50672640,50953216,51228672,51320832,51354624,51766272,
           52709376,52723712,53241856,53665792,53970944,54039552,54164480,54212608,
           54545408,54687744,54902784,54955008,55138304,55360512,55558144,56152064,
           56819712,56870912,57059328,57092096,57481216,57894912,57954304,58389504,
           58704896),
    quarter=(50488320,51012608,51080192,51177472,51945472,52101120,53376000,55269376,
             56910848,57034752,57061376,57484288,57693184,58500096,58622976,58718208),
)


def pack(box,board):
    if box==MEGA56.compact:
        return tiles(box,unpack(board,MEGA56.initial))
    return rekey(box,board,MEGA56)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA56.start]
    return Checkpoints((pose,unpack(board,MEGA48.initial)),MEGA56)


def generated(saved=None):
    for path,text in proposals(MEGA56,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text,MEGA56) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
