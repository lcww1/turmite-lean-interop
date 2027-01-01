"""The final three replay segments to the input of the checked suffix."""
from pathlib import Path
import generate_switch_guard as g
from generate_switch56 import initial

TARGET=Path(__file__).resolve().parent/'SwitchJoin'
START,STOP=58750130,g.CUT
NAMES=('FiftySeven','FiftyEight','Handoff')


def segments():
    pose,board=initial(START,(505,201,2))
    t=START
    for i,name in enumerate(NAMES,57):
        end=min(i*g.EARLY,STOP)
        states,_=g.record(t,end,pose,board)
        pose=states[end][0]
        yield name,states
        t=end
        del states


def generated():
    for name,states in segments():
        for out,source in g.files(name,states,thin=True):
            yield out,source.replace('generate_switch_guard.py','generate_switch_join.py').replace(
                'import SwitchGuard.Block','import SwitchJoin.Block').replace(
                'import SwitchGuard.'+name+'Data','import SwitchJoin.'+name+'Data')


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        if name in NAMES:
            print('Ready',name,flush=True)
