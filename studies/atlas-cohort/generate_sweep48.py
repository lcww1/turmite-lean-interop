"""Replay the two stages ending at the last loss of the 48 × 2^20 census."""
from pathlib import Path
import generate_switch_guard as g
import generate_switch48 as base

TARGET=Path(__file__).resolve().parent/'Sweep48'
NAMES=('FortyNine','LastEast')
STOP=52332729


def generated():
    pose,board=base.initial()
    start=base.START
    for i in range(43,49):
        end=i*g.EARLY
        past,_=g.record(start,end,pose,board)
        pose=past[end][0]
        del past
        start=end
    for mod,end in zip(NAMES,(49*g.EARLY,STOP)):
        states,_=g.record(start,end,pose,board)
        pose=states[end][0]
        if end==STOP and pose!=(359,566,1):
            raise ValueError('Unexpected landing')
        for name,src in g.files(mod,states,thin=True):
            yield name,src.replace('generate_switch_guard.py','generate_sweep48.py').replace(
                'import SwitchGuard.Block','import Sweep48.Block').replace(
                'import SwitchGuard.'+mod+'Data','import Sweep48.'+mod+'Data')
        del states
        start=end


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        if name in NAMES:
            print('Ready',name,flush=True)
