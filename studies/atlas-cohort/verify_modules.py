"""Rebuild all distinct measured module sets and identify every state with Mega."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_modules import (BOX, END, HERE, NAMES, PARTS, START, STEP, WORD, checkpoints,
                               jobs, place, run, setup, state_name, toolchain)
from generate_octa import tiles
from generate_sparse import FACES, trie
from audit import ALLOWED


def check_walk():
    """Walk from blank by updating phases in place and indexing compass headings."""
    x = y = direction = 0
    tape,states = {},{}
    for t in range(END+1):
        if t>=START and t%STEP==0:
            board = trie(tiles(BOX,tape))
            states[t] = f'⟨({x},{y}),.{FACES[direction]},{board}⟩'
        if t==END:
            break
        phase = tape.pop((x,y),0)
        if phase+1<len(WORD):
            tape[x,y] = phase+1
        direction = (direction+(1 if WORD[phase]=='R' else -1))%4
        x += (0,1,0,-1)[direction]
        y += (1,0,-1,0)[direction]
    if states!=checkpoints() or (x,y,direction,len(tape))!=(22,12,2,7406):
        raise ValueError('Independent walk differs from benchmark inputs')


def bridge(method):
    checks = '\n'.join(
        f'example : {state_name(method,i,t)} = at{t} := by decide +kernel'
        for i in PARTS for t in place(i))
    return f'''import Joined
import Octa.{WORD}
import Mega.Block540672
import Mega.Block557056

open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Mega.{WORD}
open TurmiteLean.Highways.Frontier.{WORD} (band)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

{checks}

theorem measured_segment : Segment grid0 (ant band) at{START} at{END} {END-START} :=
  Control.replay

theorem measured_prefix : Segment grid0 (ant band) initial at{END} {END} :=
  AtlasFrontier.Octa.{WORD}.replay.append measured_segment

#print axioms measured_segment
#print axioms measured_prefix
'''


def verify():
    check_walk()
    root,search = toolchain()
    run(HERE,'lake','build',f'Octa.{WORD}','Mega.Block540672','Mega.Block557056')
    unique = {}
    for spec,texts in jobs():
        method = spec[3].replace('B','A')
        if unique.setdefault(method,texts)!=texts:
            raise ValueError('Inconsistent modules')
    if set(unique)!=set('ACD'):
        raise ValueError('Incomplete methods')
    for method,texts in sorted(unique.items()):
        with TemporaryDirectory(prefix='modules-') as tmp:
            env = setup(Path(tmp),texts,root,search)
            for name in NAMES:
                subprocess.run([root/'bin/lean','-o',name+'.olean',name+'.lean'],
                               cwd=tmp,env=env,check=True)
            result = subprocess.run([root/'bin/lean','--stdin'],cwd=tmp,env=env,
                                    input=bridge(method),text=True,stdout=subprocess.PIPE)
            print(method,result.stdout.strip(),flush=True)
            result.check_returncode()
            for name in ('measured_segment','measured_prefix'):
                match = re.search(r"'"+name+r"' depends on axioms: \[([^\]]+)\]",result.stdout)
                if not match or not {a.strip() for a in match[1].split(',')} <= ALLOWED:
                    raise ValueError('Unexpected dependencies in '+name)


if __name__=='__main__':
    verify()
