"""Continue the verified walk with 1,024-move checkpoints and selected splits."""
from dataclasses import dataclass
from functools import cached_property

from generate_mega8 import Checkpoints, pack as rekey
from generate_mega16 import unpack
from generate_mega32 import MEGA32, checkpoints as prior
from generate_octa import BITS, FACES, Plan, module, proposals
from generate_sparse import trie


@dataclass(frozen=True)
class Adaptive(Plan):
    """Refine selected regular intervals without moving block or exit boundaries."""
    split: tuple
    quarter: tuple

    def __post_init__(self):
        super().__post_init__()
        if self.step%4:
            raise ValueError('Checkpoints must admit quarter spacing')
        all_starts = self.split+self.quarter
        if len(set(all_starts))!=len(all_starts) or any(
                t not in range(self.start,self.stop,self.step) for t in all_starts):
            raise ValueError('Need distinct and aligned interval starts')

    @cached_property
    def times(self):
        extra = {t+self.step//2 for t in self.split}
        extra.update(t+self.step*k//4 for t in self.quarter for k in (1,2,3))
        return tuple(sorted({*range(self.start,self.stop+1,self.step),*self.exits,*extra}))


# Numerical scheduling hypotheses. Replay each 1,024-move interval from a cold
# tile. Split if at least 125 tile loads or 512 consecutive visits to one tile.
# Use quarters for at least 135 loads or 550 consecutive visits. The verifier
# independently derives these schedules from actual departures.
MEGA40 = Adaptive(
    name='Mega40', prior='Mega32', start=MEGA32.stop, stop=41_943_040, step=1024, block=16_384,
    initial=MEGA32.boxes[-1], compact=(-232,-216,448,432),
    exits=(36_090_073,36_399_520,37_139_350,40_358_043),
    landings=((-217,-66,3),(-12,200,0),(-13,-201,2),(200,-7,1)),
    margins=((1,0,0,0),(0,0,0,1),(0,0,1,0),(0,1,0,0)),
    split=(33642496,33658880,33897472,33909760,34216960,34490368,35257344,35890176,
           36305920,36474880,36605952,37211136,37410816,37499904,37607424,37690368,
           38307840,38746112,38857728,38992896,39095296,39953408,40068096,41835520,
           41892864),
    quarter=(34193408,34533376,34534400,34587648,34786304,35421184,35703808,35932160,
           36550656,36828160,37721088,38518784,39955456,40197120,41456640),
)


def pack(box,board):
    return rekey(box,board,MEGA40)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA40.start]
    return Checkpoints((pose,unpack(board,MEGA32.initial)),MEGA40)


def generated(saved=None):
    if MEGA40.boxes[-1] != MEGA40.compact:
        raise ValueError('Expected the final frame to be minimal')
    for path,text in proposals(MEGA40,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        if path.name=='Compact.lean':
            text = module(MEGA40,['Mega40.Shared'],'''def tight : Replay.Frame := grid
def reduced : Snapshot := at41943040

theorem same_state : decode grid at41943040 = decode tight reduced := rfl
''','The final aligned frame needs no reduction. See Mega40 for the minimality proof.')
        yield path,text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
