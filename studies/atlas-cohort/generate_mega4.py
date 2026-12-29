"""Extend the blank control to 2^22. Retain one live tape for the checkpoint passes."""
from collections.abc import Mapping

from generate_mega2 import MEGA2, checkpoints as earlier
from generate_octa import Plan, WORD, proposals
from generate_sparse import inside

MEGA4 = Plan(
    name='Mega4', prior='Mega2', start=MEGA2.stop, stop=4_194_304, step=512, block=16_384,
    initial=MEGA2.boxes[-1], compact=(-104,-92,208,208),
    exits=(2_207_818,2_515_517,2_686_879,3_438_112,3_492_374),
    landings=((-9,-73,2),(-89,-18,3),(88,17,1),(8,104,0),(-17,-89,2)),
    margins=((0,0,1,0),(1,0,0,0),(0,1,0,0),(0,0,0,1),(0,0,1,0)),
)


class Checkpoints(Mapping):
    """Copy the requested tape on demand. Restart at the handoff for a new pass."""

    def __init__(self, origin):
        self.origin = origin
        self.wanted = frozenset(MEGA4.times)
        self.reset()

    def __iter__(self):
        return iter(MEGA4.times)

    def __len__(self):
        return len(MEGA4.times)

    def reset(self):
        self.time = MEGA4.start
        self.pose, tape = self.origin
        self.tape = tape.copy()
        self.frame = 0

    def __getitem__(self, t):
        if t not in self.wanted:
            raise KeyError(t)
        if t < self.time:
            self.reset()
        x,y,h = self.pose
        tape = self.tape
        for i in range(self.time,t):
            if not inside(MEGA4.boxes[self.frame],(x,y)):
                if (self.frame >= len(MEGA4.exits) or i != MEGA4.exits[self.frame]
                        or (x,y,h) != MEGA4.landings[self.frame]):
                    raise ValueError('Unexpected frame crossing at '+str(i))
                self.frame += 1
                if not inside(MEGA4.boxes[self.frame],(x,y)):
                    raise ValueError('Landing outside proposed padding')
            elif self.frame < len(MEGA4.exits) and i == MEGA4.exits[self.frame]:
                raise ValueError('Expected a frame exit at '+str(i))
            phase = tape.pop((x,y),0)
            if phase+1 < len(WORD):
                tape[x,y] = phase+1
            h = (h + (1 if WORD[phase]=='R' else -1)) % 4
            x += (0,1,0,-1)[h]
            y += (1,0,-1,0)[h]
        self.time = t
        self.pose = x,y,h
        return self.pose, tape.copy()


def checkpoints():
    return Checkpoints(earlier()[MEGA4.start])


def generated(saved=None):
    yield from proposals(MEGA4,checkpoints() if saved is None else saved)


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
