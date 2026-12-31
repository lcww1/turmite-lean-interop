"""Propose the single sweep through the joint last displacement."""
from pathlib import Path
import generate_switch_guard as g
import generate_switch32 as base

TARGET=Path(__file__).resolve().parent/'Sweep32'
NAME='NorthwestPair'
STOP=34465562


def generated():
    pose,board=base.initial()
    start=base.START
    for i in range(28,33):
        end=i*g.EARLY
        past,_=g.record(start,end,pose,board)
        pose=past[end][0]
        del past
        start=end
    states,_=g.record(start,STOP,pose,board)
    if states[STOP][0]!=(-265,543,0):
        raise ValueError('Unexpected landing')
    for name,src in g.files(NAME,states,thin=True):
        yield name,src.replace('generate_switch_guard.py','generate_sweep32.py').replace(
            'import SwitchGuard.Block','import Sweep32.Block').replace(
            'import SwitchGuard.'+NAME+'Data','import Sweep32.'+NAME+'Data')


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
