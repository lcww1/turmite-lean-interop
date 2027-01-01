"""Propose the period-264 entrance, including its twenty boundary marks."""
from pathlib import Path
from generate_profiles import run
from generate_gap_types import extract
from scan_waits import require

CASE = 'LLLRLRLRLLRRLLRL',42917485,264,2,2
DEST = Path(__file__).resolve().parent/'Lost260/Data.lean'


def boundary(board):
    front = [(x,y) for (x,y),k in board.items() if k and x>=-141 and y>=245 and x-y>-375]
    marks = []
    for z in sorted(front,key=lambda z:(z[0],-z[1])):
        if not marks or z[1]>marks[-1][1]:
            marks.append(z)
    require(len(front)==7306 and len(marks)==20,'exterior')
    return marks


def data(observed=None):
    if observed is None:
        observed = run(*CASE[:3])
    src = extract('Lost260',observed,CASE)
    board = observed[1]
    require(sum(bool(k) for k in board.values())==181306,'entrance size')
    # The marked exterior also requires every active nonzero in Q
    # to lie in some forward translate of the 13 by 10 broad panel.
    active = [(x,y) for (x,y),k in board.items() if k and x>=-141 and y>=245 and x-y<=-375]
    def swept(x,y):
        k = min((x+142)//2,(y-243)//2)
        return k>=0 and 0<=x+142-2*k<13 and 0<=y-243-2*k<10
    require(len(active)==26 and all(swept(x,y) for x,y in active),'unmarked exterior')
    marks = str(boundary(board)).replace(' ','')
    return src.replace('generate_gap_types.py','generate_loss260.py').replace(
        'end AtlasFrontier','def marks : List Cell := '+marks+'\nend AtlasFrontier')


if __name__=='__main__':
    require(data().encode()==DEST.read_bytes(),'proposed entrance')
