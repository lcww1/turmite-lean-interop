"""Continuation to the last loss among the 27 original extremes.

Three sites with counts 1, 2 and 3 lose their places from a distance.
The guards exclude revisits to the specific sites, not a quadrant.
"""
import generate_switch_guard as g
import generate_switch24 as parent
from pathlib import Path

TARGET=Path(__file__).resolve().parent/'Sweep27'
STAGES=(
    ('ToPair',26110849,'three'),
    ('AfterPair',27159425,'pair'),
    ('AfterThree',28208001,'pair'),
    ('ToThree',29136043,'pair'),
    ('EndSweep',29136120,''),
)


def generated():
    pose,board=parent.initial()
    start=parent.START
    for t in range(17,25):
        stop=t*g.EARLY
        past,_=g.record(start,stop,pose,board)
        pose=past[stop][0]
        del past
        start=stop
    for name,stop,guard in STAGES:
        states,_=g.record(start,stop,pose,board)
        pose=states[stop][0]
        for out,source in g.files(name,states,thin=True):
            if guard:
                source=source.replace('Segment thin','Guarded Returns24.'+guard+' thin')
                source=source.replace('Segment.append','Guarded.append')
                source=source.replace('MovingReplay.certify','GuardedReplay.certify')
            yield out,source.replace('generate_switch_guard.py','generate_sweep27.py').replace(
                'import SwitchGuard.Narrow','import Sweep27.Avoid').replace(
                'import SwitchGuard.Block','import Sweep27.Block').replace(
                'import SwitchGuard.'+name+'Data','import Sweep27.'+name+'Data')
        del states
        start=stop


if __name__=='__main__':
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        if name in {t[0] for t in STAGES}:
            print('Ready',name,flush=True)
