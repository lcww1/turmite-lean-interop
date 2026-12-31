"""Propose a continuation from the last loss through 40 × 2^20 moves.

The C++ walk only proposes a snapshot. The Lean join identifies its
full contents with the previously verified NorthwestPair checkpoint.
"""
from pathlib import Path
import subprocess
import tempfile
import generate_switch_guard as g

HERE=Path(__file__).resolve().parent
TARGET=HERE/'Switch40'
START,STOP=34465562,40*g.EARLY
NAMES=('ThirtyThree','ThirtyFour','ThirtyFive','ThirtySix','ThirtySeven','ThirtyEight','ThirtyNine','Forty')


def initial():
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'replay'
        subprocess.run(['c++','-std=c++17','-O3',HERE/'replay_frontier.cpp','-o',exe],check=True)
        raw = subprocess.check_output([exe],input=f'{g.WORD} {START}\n'.encode())
    header,grid = raw.split(b'\n',1)
    x,y,h,w,e,s,n = map(int,header.split())
    if len(grid)!=(e-w+1)*(n-s+1) or (x,y,h)!=(-265,543,0):
        raise ValueError('Wrong continuation pose')
    board = {}
    for i,c in enumerate(grid):
        if c:
            g.insert(board,w+i%(e-w+1),s+i//(e-w+1),c)
    return (x,y,h),board


def segments():
    pose,board=initial()
    t=START
    for i,name in enumerate(NAMES,33):
        end=i*g.EARLY
        states,_=g.record(t,end,pose,board)
        pose=states[end][0]
        yield name,states
        t=end
        del states


def generated():
    for name,states in segments():
        for out,source in g.files(name,states,thin=True):
            yield out,source.replace('generate_switch_guard.py','generate_switch40.py').replace(
                'import SwitchGuard.Block','import Switch40.Block').replace(
                'import SwitchGuard.'+name+'Data','import Switch40.'+name+'Data')


if __name__=='__main__':
    TARGET.mkdir(exist_ok=True)
    for name,src in generated():
        f=TARGET/(name+'.lean')
        if not f.is_file() or f.read_text()!=src:
            f.write_text(src)
        if name in NAMES:
            print('Ready',name,flush=True)
