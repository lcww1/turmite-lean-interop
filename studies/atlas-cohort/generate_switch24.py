"""Resume the two-visit corner proof in the narrow frame, through 24 × 2^20 moves.

The first stage starts at the exact state of the loss at 17,276,019.
The subsequent stages use the existing per-million layout. The start
of the first stage is checked against the earlier result by conversion.
"""
from pathlib import Path
import generate_switch_guard as g
from generate_switch16 import LOSS

HERE=Path(__file__).resolve().parent
TARGET=HERE/'Switch24'
START,STOP=LOSS,24*g.EARLY
NAMES=('Seventeen','Eighteen','Nineteen','Twenty','TwentyOne','TwentyTwo','TwentyThree','TwentyFour')


def initial():
    """Untrusted proposal in the original grid, before narrowing."""
    x=y=h=0
    board={}
    for _ in range(START):
        k=g.key(x,y)
        j=4*((x+561)%16+16*((y+545)%16))
        v=board.get(k,0)
        c=(v>>j)&15
        board[k]=v+((((c+1)%15)-c)<<j)
        if not board[k]:
            del board[k]
        h=(h+(1 if g.WORD[c]=='R' else -1))%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if (x,y)!=(376,331):
        raise ValueError((x,y))
    return (x,y,h),board


def segments():
    pose,board=initial()
    t=START
    for i,name in enumerate(NAMES,17):
        end=i*g.EARLY
        states,_=g.record(t,end,pose,board)
        pose=states[end][0]
        yield name,states
        t=end
        del states


def subdivide(source,state):
    # The last interval of this block is an outlier in the reduction profile.
    # Use three local board patches without changing the block interface.
    statement = 'theorem part18890752 : Segment thin word at18889728 at18890752 1024 :='
    old=statement+'\n  MovingReplay.certify (by decide +kernel)'
    if source.count(old)!=1:
        raise ValueError('Unexpected interval at 18,889,728')
    lines,term=g.refine(18889728,state)
    return source.replace(old,'\n'.join(lines+[statement,'  '+term]))


def generated():
    for name,states in segments():
        # files() remaps the grid from 71 to 69 tile columns in place.
        # Local patches must first read the original coordinate system.
        if name=='Nineteen':
            original=states[18889728]
        for out,source in g.files(name,states,thin=True):
            if out=='Block18890752':
                source=subdivide(source,original)
            yield out,source.replace('generate_switch_guard.py','generate_switch24.py').replace(
                'import SwitchGuard.Block','import Switch24.Block').replace(
                'import SwitchGuard.'+name+'Data','import Switch24.'+name+'Data')


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        if name in NAMES:
            print('Ready',name,flush=True)
