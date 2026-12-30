"""Continue the verified walk using adaptive checkpoints and join the terminal state."""
from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack
from generate_mega40 import Adaptive
from generate_mega88 import MEGA88, checkpoints as prior
from generate_octa import BITS, FACES, proposals
from generate_sparse import trie


# Keep the previous memory policy fixed. The verifier independently checks
# the proposed split positions against every physical departure in this block.
MEGA100 = Adaptive(
    name='Mega100', prior='Mega88', start=MEGA88.stop, stop=102_367_232, step=1024, block=16_384,
    initial=MEGA88.boxes[-1], compact=(-328,-280,608,576),
    exits=(92794292, 95313813),
    landings=((-58,280,0),(-313,6,3)),
    margins=((0,0,0,1),(1,0,0,0)),
    split=(92507136, 92716032, 93138944, 93275136, 93787136, 93961216, 94676992, 94689280,
           95228928, 95418368, 96561152, 96903168, 96984064, 97068032, 97503232, 97527808,
           97854464, 98971648, 99219456, 99255296, 99667968, 100019200, 100077568, 100306944,
           101225472),
    quarter=(92547072, 92591104, 92759040, 92854272, 94970880, 95045632, 95075328, 96144384,
             96378880, 96478208, 96948224, 97295360, 97631232, 97813504, 98456576, 99159040,
             99610624, 99849216, 100152320, 100291584, 100395008, 100478976, 100673536, 101753856,
             101790720, 101857280, 101999616),
)


def pack(box,board):
    return rekey(box,board,MEGA100)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA100.start]
    return Checkpoints((pose,unpack(board,MEGA88.initial)),MEGA100)


def guarded(text):
    """Throughout this stage, check the physical window as well as the tile frame."""
    return (text.replace(' : Segment ', ' : Mega88.Guarded Mega88.window88 ')
            .replace('MovingReplay.certify', 'Mega88.Guarded.certify')
            .replace('Segment.append', 'Mega88.Guarded.append'))


def generated(saved=None):
    for path,text in proposals(MEGA100,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        if path.name=='Compact.lean':
            # We compare the terminal state directly with Mega56Handoff.
            continue
        elif path.stem.startswith('Block'):
            text = guarded(text)
        elif path.name!='Shared.lean':
            # Every continuation checks the guard, including the first.
            lines = text.splitlines(keepends=True)
            for n in range(len(MEGA100.boxes)):
                first = next(i for i,l in enumerate(lines) if l.startswith(f'theorem continuation{n} :'))
                lines[first] = guarded(lines[first])
                lines[first+1] = guarded(lines[first+1])
            text = ''.join(lines)
            for n in range(len(MEGA100.boxes)):
                text = text.replace(f'.append continuation{n}\n',f'.append continuation{n}.segment\n')
            text = text.replace('Only the checked prefix is closed. The later entrance is still open.',
                                'The final moves are supplied by Mega56Handoff.')
        yield path,text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
