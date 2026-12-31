"""The next eight 2^20-move segments of the narrow-frame switch.

An additional guarded replay locates the first loss of the two-visit corner.
The simulation proposes checkpoints. Lean composes the blocks and checks
the first checkpoint against the preceding Lean endpoint by conversion.
"""
from pathlib import Path
import generate_switch_guard as g

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Switch16'
START, STOP = 8*g.EARLY, 16*g.EARLY
NAMES = ('Ninth','Tenth','Eleventh','Twelfth','Thirteenth','Fourteenth','Fifteenth','Sixteenth')
LOSS = 17276019


def segments():
    pose,board = (0,0,0),{}
    for t in range(0,STOP,g.EARLY):
        states,_ = g.record(t,t+g.EARLY,pose,board)
        pose = states[t+g.EARLY][0]
        if t>=START:
            yield NAMES[(t-START)//g.EARLY],states
        del states
    yield 'Coda',g.record(STOP,LOSS,pose,board)[0]


def bisect(source,mid):
    """Add a single local midpoint without changing the shared inputs."""
    statement = 'theorem part10223616 : Segment thin word at10222592 at10223616 1024 :='
    old = statement+'\n  MovingReplay.certify (by decide +kernel)'
    new = f"""{mid}
{statement}
  Segment.append (b:=mid10223104) (m:=512) (n:=512)
    (MovingReplay.certify (by decide +kernel)) (MovingReplay.certify (by decide +kernel))"""
    if source.count(old)!=1:
        raise ValueError('Unexpected 10,222,592 interval')
    return source.replace(old,new)


def generated():
    for name,states in segments():
        if name=='Tenth':
            lines,_ = g.refine(10222592,states[10222592])
            mid = lines[1].replace('def at10223104','def mid10223104')
        for out,source in g.files(name,states,thin=True):
            if out=='Block10223616':
                source=bisect(source,mid)
            if name=='Coda':
                source = (source.replace('import SwitchGuard.Narrow','import Switch16.Clear')
                          .replace('Segment thin','Guarded clear thin')
                          .replace('Segment.append','Guarded.append')
                          .replace('MovingReplay.certify','GuardedReplay.certify'))
            yield out,source.replace('generate_switch_guard.py','generate_switch16.py').replace(
                'import SwitchGuard.Block','import Switch16.Block').replace(
                'import SwitchGuard.'+name+'Data','import Switch16.'+name+'Data')


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f = TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        if name in NAMES:
            print('Ready',name,flush=True)
