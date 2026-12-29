"""Extend the million-move control to 2^21 with four exact changes of frame."""
from generate_mega import MEGA, checkpoints as earlier
from generate_octa import Plan, continue_walk, proposals


MEGA2 = Plan(
    name='Mega2', prior='Mega', start=MEGA.stop, stop=2_097_152, step=512, block=16_384,
    initial=MEGA.boxes[-1], compact=(-76,-72,160,176),
    exits=(1_237_136,1_696_591,1_866_961,2_062_568),
    landings=((16,72,0),(72,15,1),(-73,-18,3),(16,88,0)),
    margins=((0,0,0,1),(0,1,0,0),(1,0,0,0),(0,0,0,1)),
)


def checkpoints():
    return continue_walk(MEGA2,earlier()[MEGA2.start])


def generated(saved=None):
    yield from proposals(MEGA2,checkpoints() if saved is None else saved)


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
