"""Continue the verified walk using adaptive checkpoints and compact the endpoint."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack, compact_module
from generate_mega40 import Adaptive
from generate_mega80 import MEGA80, checkpoints as prior
from generate_octa import BITS, FACES, proposals, tiles
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA88 = Adaptive(
    name='Mega88', prior='Mega80', start=MEGA80.stop, stop=92_274_688, step=1024, block=16_384,
    initial=MEGA80.boxes[-1], compact=(-309,-266,576,544),
    exits=(85387438, 91457295),
    landings=((-67,-265,2),(264,165,1)),
    margins=((0,0,1,0),(0,1,0,0)),
    split=(84563968, 85298176, 85369856, 86240256, 86493184, 86797312, 86865920, 87038976,
           87341056, 87358464, 87811072, 88599552, 89973760, 90159104, 90314752,
           90462208, 91172864, 91398144, 91658240, 91983872, 92172288, 92192768),
    quarter=(84094976, 85101568, 86001664, 86318080, 86707200, 88752128, 88936448, 89657344,
           90355712, 90627072, 91426816, 91822080),
)


def pack(box,board):
    if box==MEGA88.compact:
        return tiles(box,unpack(board,MEGA88.initial))
    return rekey(box,board,MEGA88)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA88.start]
    return Checkpoints((pose,unpack(board,MEGA80.initial)),MEGA88)


def guarded(text):
    """After the first padding, check the physical window as well as the tile frame."""
    return (text.replace(' : Segment ', ' : Guarded window88 ')
            .replace('MovingReplay.certify', 'Guarded.certify')
            .replace('Segment.append', 'Guarded.append'))


def generated(saved=None):
    for path,text in proposals(MEGA88,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        if path.name=='Compact.lean':
            text = compact_module(text,MEGA88)
        elif path.name=='Shared.lean':
            text = text.replace('import Mega80.Shared','import Mega80.Shared\nimport Mega88.Guard')
        elif path.stem.startswith('Block'):
            if int(path.stem[5:]) > MEGA88.exits[0]:
                text = guarded(text)
        else:
            # The aggregate prefix remains a normal Segment. The two continuations
            # through larger frames also export their physical write bounds.
            lines = text.splitlines(keepends=True)
            for n in (1,2):
                first = next(i for i,l in enumerate(lines) if l.startswith(f'theorem continuation{n} :'))
                lines[first] = guarded(lines[first])
                lines[first+1] = guarded(lines[first+1])
                text = ''.join(lines)
            for n in (1,2):
                text = text.replace(f'.append continuation{n}\n',f'.append continuation{n}.segment\n')
        yield path,text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
