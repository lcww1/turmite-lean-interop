"""Compare one, two and four reductions using the same seven intervals.

The generator chose four parts in each case. Every trial uses the original
snapshot literals and rechecks the specified lengths from scratch, without
calling any replay proof from the imported block. This measures reduction
and composition, excluding construction of the snapshots themselves.
"""
import argparse
from pathlib import Path
import os
import re
import resource
import statistics
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
END=18022400
PRELUDE="""import Switch24.Block18022400
namespace AtlasFrontier.SwitchGuard.Eighteen
open TurmiteInterop TurmiteInterop.SparseReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
"""


def sample():
    text=(HERE/f'Switch24/Block{END}.lean').read_text()
    spans=dict((int(a),int(n)) for a,n in re.findall(
        r'theorem part\d+ : Segment thin word at(\d+) at\d+ (\d+) :=',text))
    starts=[t for t in range(END-16384,END,1024) if spans[t]==256]
    if len(starts)!=7 or not all(spans[t+256*i]==256 for t in starts for i in range(4)):
        raise ValueError(spans)
    return starts


def trial(starts,parts,outlier):
    step=PRELUDE.replace('18022400','18890752').replace('Eighteen','Nineteen') if outlier else PRELUDE
    lines=[step]
    for t in starts:
        def proof(a,n,d):
            if d==1:
                return 'MovingReplay.certify (by decide +kernel)'
            k=n//2
            return (f'Segment.append (b:=at{a+k}) (m:={k}) (n:={k}) '
                    f'({proof(a,k,d//2)}) ({proof(a+k,k,d//2)})')
        lines.append(f'theorem trial{t} : Segment thin word at{t} at{t+1024} 1024 :=\n  '+proof(t,1024,parts))
    lines.append('end AtlasFrontier.SwitchGuard.'+('Nineteen' if outlier else 'Eighteen'))
    return '\n'.join(lines)+'\n'


def measure(outlier=False):
    starts=[18889728] if outlier else sample()
    print('Starts',starts,flush=True)
    path=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=HERE,text=True).strip()
    env=dict(os.environ,LEAN_PATH=path,LEAN_NUM_THREADS='1')
    times={p:[] for p in (1,2,4)}
    with tempfile.TemporaryDirectory() as folder:
        file=Path(folder)/'Trial.lean'
        print('round,parts,user,elapsed',flush=True)
        for i,order in enumerate(((1,2,4),(2,4,1),(4,1,2)),1):
            for p in order:
                file.write_text(trial(starts,p,outlier))
                before=resource.getrusage(resource.RUSAGE_CHILDREN)
                start=time.monotonic()
                try:
                    subprocess.run(['lean','-j1',file],cwd=HERE,env=env,check=True,
                                   timeout=30 if outlier and p==1 else None)
                except subprocess.TimeoutExpired:
                    print(f'{i},{p},timeout,30',flush=True)
                    continue
                user=resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime-before.ru_utime
                times[p].append(user)
                print(f'{i},{p},{user:.3f},{time.monotonic()-start:.3f}',flush=True)
    print('Median user seconds', {k:round(statistics.median(t),3) for k,t in times.items() if len(t)==3})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--outlier',action='store_true',help='test the anomalous interval with a 30 s limit on each unsplit trial')
    measure(parser.parse_args().outlier)
