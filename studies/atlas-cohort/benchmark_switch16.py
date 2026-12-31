"""Time a local subdivision of the slowest 16,384-step switch build.

Each trial redoes the reduction on the imported inputs. It never refers to
the previously compiled proof. User CPU includes importing the block, plus
any intermediate snapshots and composition required by a split.
"""
from pathlib import Path
import os
import resource
import subprocess
import tempfile
import time
import statistics
import generate_switch_guard as g

START,END = 10207232,10223616
PRELUDE = """import Switch16.Block10223616
namespace AtlasFrontier.SwitchGuard.Tenth
open TurmiteInterop TurmiteInterop.SparseReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
"""


def inputs(d):
    exe = d/'replay'
    subprocess.run(['c++','-std=c++17','-O3',g.HERE/'replay_frontier.cpp','-o',exe],check=True)
    data = subprocess.check_output([exe],input=f'{g.WORD} {START}\n'.encode())
    header,raw=data.split(b'\n',1)
    x,y,h,w,e,s,n=map(int,header.split())
    board={}
    if len(raw)!=(e-w+1)*(n-s+1):
        raise ValueError('Shape')
    for i,v in enumerate(raw):
        if v:
            g.insert(board,w+i%(e-w+1),s+i//(e-w+1),v)
    states,_=g.record(START,END,(x,y,h),board)
    if sorted(states)!=list(range(START,END+1,1024)):
        raise ValueError('Block already subdivided')
    return states


def measure():
    path = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=g.HERE,text=True).strip()
    env=dict(os.environ,LEAN_PATH=path,LEAN_NUM_THREADS='1')
    with tempfile.TemporaryDirectory() as folder:
        d=Path(folder)
        states=inputs(d)
        def check(a,divisions):
            if divisions==1:
                lines,term=[],'MovingReplay.certify (by decide +kernel)'
            else:
                lines,term=g.refine(a,states[a])
                if divisions==2:
                    lines=[lines[1]]
                    term='Segment.append (b:=at'+str(a+512)+') (m:=512) (n:=512)\n    (MovingReplay.certify (by decide +kernel)) (MovingReplay.certify (by decide +kernel))'
            lines.extend([f'theorem trial : Segment thin word at{a} at{a+1024} 1024 :=',
                          '  '+term,'end AtlasFrontier.SwitchGuard.Tenth'])
            file=d/'Trial.lean'
            file.write_text(PRELUDE+'\n'.join(lines)+'\n')
            before=resource.getrusage(resource.RUSAGE_CHILDREN)
            begin=time.monotonic()
            subprocess.run(['lean','-j1',file],cwd=g.HERE,env=env,check=True)
            user=resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime-before.ru_utime
            print(a,divisions,round(user,3),round(time.monotonic()-begin,3),flush=True)
            return user
        print('Start, divisions, user seconds, wall seconds',flush=True)
        sample={a:check(a,1) for a in range(START,END,1024)}
        target=max(sample,key=sample.get)
        print('Slowest',target,'screen median',statistics.median(sample.values()),flush=True)
        times={k:[] for k in [1,2,4]}
        for order in [[1,2,4],[2,4,1],[4,1,2]]:
            for k in order:
                times[k].append(check(target,k))
        print('Median user seconds', {k:statistics.median(t) for k,t in times.items()})


if __name__=='__main__':
    measure()
