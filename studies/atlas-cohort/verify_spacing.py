"""Compile each timed text unchanged and use its theorem on the actual Quad walk."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_spacing import HERE, WORD, jobs
from verify_frontier import run
from audit import ALLOWED

BRIDGE = '''import Control
import Frontier1296.Spacing
open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Quad.LLRRRRLRRLRLRLRR
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem measured_prefix : Segment AtlasFrontier.Quad.LLRRRRLRRLRLRLRR.grid (ant band) initial at262144 262144 :=
  Short.Through1296.Spacing.complete Control.replay
#print axioms measured_prefix
'''


def verify():
    run(HERE,'lake','build','Frontier1296.Spacing')
    def setting(name):
        return run(HERE,'lake','env','printenv',name,stdout=subprocess.PIPE).stdout.strip()
    root = Path(setting('LEAN_SYSROOT'))
    search = setting('LEAN_PATH')
    texts = {}
    for spec,text in jobs():
        step = spec[7]
        if (spec[2]!=WORD or texts.setdefault(step,text)!=text or
                spec[4:7]!=(245760,262144,16384)):
            raise ValueError('Inconsistent benchmark segment')
    if sorted(texts)!=[128,256,512,1024,2048]:
        raise ValueError('Expected five spacings')
    for spacing,text in sorted(texts.items()):
        with TemporaryDirectory(prefix='spacing-') as tmp:
            env = dict(os.environ,LEAN_PATH=tmp+os.pathsep+search,LEAN_SYSROOT=str(root))
            src = Path(tmp)/'Control.lean'
            src.write_bytes(text.encode())
            subprocess.run([root/'bin/lean','-o','Control.olean','Control.lean'],
                           cwd=tmp,env=env,check=True)
            check = subprocess.run([root/'bin/lean','--stdin'],cwd=tmp,env=env,
                                   input=BRIDGE,text=True,stdout=subprocess.PIPE)
            print(spacing,check.stdout.strip(),flush=True)
            check.check_returncode()
            match = re.search(r"\x27measured_prefix\x27 depends on axioms: \[([^\]]+)\]",check.stdout)
            if not match or not {a.strip() for a in match[1].split(',')} <= ALLOWED:
                raise ValueError('Unexpected dependency in benchmark')


if __name__=='__main__':
    verify()
