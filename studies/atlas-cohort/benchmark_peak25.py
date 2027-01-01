"""Propose and time a single late block. This does not certify its starting board."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from generate_peak25 import CASE
from generate_profiles import run
from generate_segments import panel, tree
from generate_sparse import snapshot
from scan_waits import HERE, require


def generate(size=2048,*,case=CASE,study="Peak25",nonzero=875841,observed=None):
    word,t,_,_,_ = case
    n = 16384
    path,board,(x,y,h),last,pose = run(word,t-n,n) if observed is None else observed
    board = board.copy()
    # Keep the whole board. The bounds include every departure in the
    # numerically proposed prefix, including the sites whose colours wrapped.
    a = min(x for x,y in last)//16
    b = min(y for x,y in last)//16
    w = max(x for x,y in last)//16+1-a
    d = max(y for x,y in last)//16+1-b
    frame = 16*a,16*b,16*w,16*d
    prefix = f'''import {study}.Data
import TurmiteInterop.MovingReplay
namespace AtlasFrontier.LastFailure.{study}.Late
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def grid : Replay.Frame := ⟨{panel(frame)[1:-1]},4⟩
'''
    tiles = {}
    def token(m):
        lit = m[0]
        if lit=='0x0':
            return '0'
        return tiles.setdefault(lit,'tile'+str(len(tiles)))
    parts,decl = [],[]
    for i in range(n+1):
        if i%size==0:
            tape = {z:k for z,k in board.items() if k}
            text = re.sub(r'0x[0-9a-f]+',token,snapshot(frame,4,(x,y,h),tape,True))
            decl.append(f'def at{i} : Snapshot := {text}')
            if i:
                parts.append(f'part{i}')
                decl.append(f'''theorem part{i} : Segment grid (ant band) at{i-size} at{i} {size} :=
  MovingReplay.certify (by decide +kernel)''')
        if i==n:
            break
        require((x,y)==path[i],i)
        old = board.get((x,y),0)
        board[x,y] = (old+1)%len(word)
        h = (h+(3 if word[old]=='L' else 1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    require(board==last and (x,y,h)==pose and len(tape)==nonzero,'late endpoint')
    print('Late frame',frame,'nonzero cells',len(tape),'distinct tile values',len(tiles),flush=True)
    constants = [f'def {key} : Nat := {value}' for value,key in tiles.items()]
    decl.append(f'''theorem replay : Segment grid (ant band) at0 at{n} {n} :=
  {tree(parts).replace('Frame.Segment.append','Segment.append')}

#print axioms replay
end AtlasFrontier.LastFailure.{study}.Late
''')
    return prefix+'\n'.join(constants+decl)


def check(size):
    with TemporaryDirectory() as tmp:
        source = Path(tmp)/'Late.lean'
        source.write_bytes(generate(size).encode())
        print('Input',source.stat().st_size,'bytes',sha256(source.read_bytes()).hexdigest(),flush=True)
        start = perf_counter()
        subprocess.run(['lake','env','lean','-j1',str(source)],check=True,cwd=HERE)
        print(f'Late block only, {size} moves per segment, {perf_counter()-start:.2f} s')


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--segment',type=int,choices=(512,1024,2048),default=2048)
    check(p.parse_args().segment)
