"""Propose the period-260 entrance and check the two exceptional rays."""
from pathlib import Path
from generate_profiles import run
from generate_gap_types import extract
from scan_waits import require

CASE = 'LRLRLRRLRRRLLRL',86636585,260,2,-2
DEST = Path(__file__).resolve().parent/'TwoWait/Data.lean'


def data(observed=None):
    if observed is None:
        observed = run(*CASE[:3])
    src = extract('TwoWait',observed,CASE)
    board = observed[1]
    q = [(x,y) for (x,y),v in board.items() if v and x>=438 and y<=266]
    require(len(q)==32353 and all(x+y<690 for x,y in q),'quadrant')
    marks = []
    for x,y in sorted(q,key=lambda t:(-t[1],-t[0])):
        if not marks or x>marks[-1][0]:
            marks.append((x,y))
    require(len(marks)==46,'marks')
    require([board.get((x,198),0) for x in range(466,471)]==[0,0,0,1,1],'base')
    require(board.get((513,154),0)==4,'partner of west at 22')
    for x,m in [(469,23),(470,22)]:
        same = [k for k in range(11,1+(max(a for a,b in q)-x)//2)
                if board.get((x+2*k,198-2*k),0)==1]
        require(same==[m],(x,same))
    return src.replace('generate_gap_types.py','generate_two_wait.py').replace(
        'end AtlasFrontier','def marks : List Cell := '+str(marks).replace(' ','')+
        '\nend AtlasFrontier')


if __name__=='__main__':
    require(data().encode()==DEST.read_bytes(),'proposed entrance')
