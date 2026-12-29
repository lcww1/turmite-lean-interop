"""Extend Octa with a 512-move cadence and three exact changes of frame."""
from generate_octa import OCTA, Plan, checkpoints as earlier, continue_walk, proposals

MEGA = Plan(
    name='Mega', prior='Octa', start=OCTA.stop, stop=1_048_576, step=512, block=16_384,
    initial=OCTA.boxes[-1], compact=(-62,-72,128,144),
    exits=(778_501,806_463,1_046_450),
    landings=((-57,-12,3),(56,25,1),(-5,-57,2)),
    margins=((1,0,0,0),(0,1,0,0),(0,0,1,0)),
)


def checkpoints():
    return continue_walk(MEGA,earlier()[MEGA.start])


def generated(saved=None):
    yield from proposals(MEGA,checkpoints() if saved is None else saved)


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
