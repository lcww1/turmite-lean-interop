"""Extend the blank control to 2^23. Retain one live tape for the checkpoint passes."""
from collections.abc import Mapping

from generate_mega4 import MEGA4, checkpoints as earlier
from generate_octa import BITS, FACES, Plan, WORD, module, proposals, tiles
from generate_sparse import inside, trie

MEGA8 = Plan(
    name='Mega8', prior='Mega4', start=MEGA4.stop, stop=8_388_608, step=512, block=16_384,
    initial=MEGA4.boxes[-1], compact=(-136,-120,256,256),
    exits=(4_280_893,5_127_144,6_288_697,6_415_763,6_689_230),
    landings=((-105,-30,3),(-8,120,0),(-121,26,3),(104,15,1),(-13,-105,2)),
    margins=((1,0,0,0),(0,0,0,1),(1,0,0,0),(0,1,0,0),(0,0,1,0)),
)


def pack(box,board,plan=MEGA8):
    """Change tile keys at a frame exit, preserving physical 16-cell alignment."""
    x,y,w,h = box
    west,south,_,_ = plan.initial
    if (west-x)%16 or (south-y)%16 or w%16 or h%16:
        raise ValueError('Tile origins must agree')
    dx,dy = (west-x)//16,(south-y)//16
    result = {}
    for (i,j),value in board.items():
        if not (0<=i+dx<w//16 and 0<=j+dy<h//16 and 0<value<1<<(256*BITS)):
            raise ValueError('Tile outside the proposed frame or phase width')
        result[i+dx+(j+dy)*(w//16)] = value
    return result


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


class Checkpoints(Mapping):
    """Keep packed tiles keyed relative to the inherited southwest corner."""

    def __init__(self, origin, plan=MEGA8):
        self.plan = plan
        self.origin = origin
        self.wanted = frozenset(self.plan.times)
        self.reset()

    def __iter__(self):
        return iter(self.plan.times)

    def __len__(self):
        return len(self.plan.times)

    def reset(self):
        self.time = self.plan.start
        self.pose, tape = self.origin
        cols = self.plan.initial[2]//16
        self.board = {(k%cols,k//cols):v for k,v in tiles(self.plan.initial,tape).items()}
        self.frame = 0

    def __getitem__(self, t):
        if t not in self.wanted:
            raise KeyError(t)
        if t < self.time:
            self.reset()
        x,y,h = self.pose
        board = self.board
        west,south,_,_ = self.plan.initial
        for i in range(self.time,t):
            if not inside(self.plan.boxes[self.frame],(x,y)):
                if (self.frame >= len(self.plan.exits) or i != self.plan.exits[self.frame]
                        or (x,y,h) != self.plan.landings[self.frame]):
                    raise ValueError('Unexpected frame crossing at '+str(i))
                self.frame += 1
                if not inside(self.plan.boxes[self.frame],(x,y)):
                    raise ValueError('Landing outside proposed padding')
            elif self.frame < len(self.plan.exits) and i == self.plan.exits[self.frame]:
                raise ValueError('Expected a frame exit at '+str(i))
            col,u = divmod(x-west,16)
            row,v = divmod(y-south,16)
            tile = board.get((col,row),0)
            offset = BITS*(u+16*v)
            phase = (tile>>offset) & ((1<<BITS)-1)
            tile += (((phase+1)%len(WORD) - phase) << offset)
            if tile:
                board[col,row] = tile
            else:
                del board[col,row]
            h = (h + (1 if WORD[phase]=='R' else -1)) % 4
            x += (0,1,0,-1)[h]
            y += (1,0,-1,0)[h]
        self.time = t
        self.pose = x,y,h
        return self.pose, board.copy()


def checkpoints():
    return Checkpoints(earlier()[MEGA8.start])


def generated(saved=None):
    if MEGA8.compact != MEGA8.boxes[-1]:
        raise ValueError('A different compact alignment would need a separate proof')
    for path,text in proposals(MEGA8,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        if path.name=='Compact.lean':
            text = module(MEGA8,['Mega8.Shared','Octa.Repack'],
                          '''abbrev tight := grid
abbrev reduced := at8388608

theorem repacked : tight = grid ∧ reduced = at8388608 := ⟨rfl,rfl⟩

theorem same_state : decode grid at8388608 = decode tight reduced := rfl
''', 'The aligned endpoint is already minimal among whole-tile frames.')
        yield path,text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
