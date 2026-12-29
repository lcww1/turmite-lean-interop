"""Recompile nine distinct timed sources and reuse them in existing blank proofs."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_cross import HERE, STRIDES, TARGETS, append, jobs
from verify_frontier import run
from audit import ALLOWED, check_axioms


def bridge(word,index):
    """Force the same rule, frame, time, pose and entire tape, then check continuation."""
    suffix = append([f'part{t}' for t in range(16384,32768,1024)])
    return f'''import Control
import Frontier1296.Moves{index:02d}
open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Short.Through1296
open AtlasFrontier.Short.Through1296.Run{word}
open TurmiteLean.Highways.Frontier.{word} (band)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem measured_prefix : Segment wide (ant band) initial at16384 16384 :=
  Control.replay

theorem measured_walk : Segment wide (ant band) initial at32768 32768 :=
  measured_prefix.append {suffix}

#print axioms measured_prefix
#print axioms measured_walk
'''


def verify():
    run(HERE,'lake','build','Frontier1296.Cross',
        *(f'Frontier1296.Moves{i:02d}' for i,*_ in TARGETS.values()))
    check_axioms(HERE,['Frontier1296.Cross'],[
        'TurmiteInterop.MovingReplay.'+theorem
        for theorem in ('blocks_split','loads_split','pairSavings_le','blocks_double')])
    def setting(name):
        return run(HERE,'lake','env','printenv',name,stdout=subprocess.PIPE).stdout.strip()
    root = Path(setting('LEAN_SYSROOT'))
    search = setting('LEAN_PATH')
    texts = {}
    for spec,text in jobs():
        word,step = spec[2],spec[7]
        if (texts.setdefault((word,step),text)!=text or spec[4:7]!=(0,16384,16384)):
            raise ValueError('Inconsistent benchmark segment')
    if set(texts)!={(word,step) for word in TARGETS for step in STRIDES.values()}:
        raise ValueError('Incomplete benchmark coverage')
    for (word,step),text in sorted(texts.items()):
        with TemporaryDirectory(prefix='cross-') as tmp:
            env = dict(os.environ,LEAN_PATH=tmp+os.pathsep+search,LEAN_SYSROOT=str(root))
            src = Path(tmp)/'Control.lean'
            src.write_bytes(text.encode())
            subprocess.run([root/'bin/lean','-o','Control.olean','Control.lean'],
                           cwd=tmp,env=env,check=True)
            check = subprocess.run([root/'bin/lean','--stdin'],cwd=tmp,env=env,
                                   input=bridge(word,TARGETS[word][0]),text=True,
                                   stdout=subprocess.PIPE)
            print(word,step,check.stdout.strip(),flush=True)
            check.check_returncode()
            for name in ('measured_prefix','measured_walk'):
                match = re.search(r"'"+name+r"' depends on axioms: \[([^\]]+)\]",check.stdout)
                if not match or not {a.strip() for a in match[1].split(',')} <= ALLOWED:
                    raise ValueError('Unexpected dependency in '+name)


if __name__=='__main__':
    verify()
