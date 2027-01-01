"""Propose replay blocks covering the first losses at the 56 × 2^20 checkpoint."""
from pathlib import Path
import generate_switch_guard as g
import generate_switch56 as base

TARGET=Path(__file__).resolve().parent/'Sweep56'
NAMES=('LastSouth',)
STOP=58750130


def generated():
    pose,board=base.initial(base.STOP,(36,452,0))
    states,_=g.record(base.STOP,STOP,pose,board)
    if states[STOP][0]!=(505,201,2):
        raise ValueError('Unexpected final landing')
    for name,src in g.files('LastSouth',states,thin=True):
        yield name,src.replace('generate_switch_guard.py','generate_sweep56.py').replace(
            'import SwitchGuard.Block','import Sweep56.Block').replace(
            'import SwitchGuard.LastSouthData','import Sweep56.LastSouthData')


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
