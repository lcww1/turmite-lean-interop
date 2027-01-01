"""Time elaboration *and* LeanChecker on identical late 16,384-move segments.

Run from this directory with lake env python3 -B time_mature.py OUTPUT.csv.
No proof that these proposed starting snapshots follow from blank is implied.
"""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import os
from pathlib import Path
import platform
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from benchmark_peak25 import generate
from generate_profiles import run
from generate_peak25 import CASE as PEAK
from generate_loss260 import CASE as LOSS
from scan_waits import require

N = 16384
JOBS = [('Lost260',LOSS,181306),('Peak25',PEAK,875841)]
FIELDS = ('sample','round','step','phase','wall_s','cpu_s','rss_mib','load1','bytes','sha256')


def measure(directory,phase):
    # Use the real Lean executable so the RSS and CPU figures include the prover.
    args = [shutil.which('lean'),'-j1']
    if phase=='build':
        args.extend(['-o','Late.olean','Late.lean'])
    else:
        args.append('Check.lean')
    env = dict(os.environ,LEAN_NUM_THREADS='1')
    env['LEAN_PATH'] = os.pathsep.join([str(directory),*map(os.path.abspath,env['LEAN_PATH'].split(os.pathsep))])
    load = os.getloadavg()[0]
    start = perf_counter()
    proc = subprocess.Popen(args,cwd=directory,env=env)
    _,status,usage = os.wait4(proc.pid,0)
    proc.returncode = os.waitstatus_to_exitcode(status)
    wall = perf_counter()-start
    require(proc.returncode==0,(phase,status))
    size = usage.ru_maxrss/(1024**2 if platform.system()=='Darwin' else 1024)
    return round(wall,3),round(usage.ru_utime+usage.ru_stime,3),round(size,1),round(load,2)


def main(output,rounds):
    print(platform.system(),platform.machine(),subprocess.check_output(['lean','-v'],text=True))
    with output.open('x') as result, TemporaryDirectory() as temp:
        csvfile = csv.writer(result,lineterminator='\n')
        csvfile.writerow(FIELDS)
        root = Path(temp).resolve()
        for study,case,nonzero in JOBS:
            observed = run(case[0],case[1]-N,N)
            for step in (512,1024,2048):
                d = root/f'{study}-{step}'
                d.mkdir()
                src = generate(step,case=case,study=study,nonzero=nonzero,observed=observed)
                (d/'Late.lean').write_bytes(src.encode())
                (d/'Check.lean').write_text('import LeanChecker\nopen Lean\n#eval replayFromImports `Late\n')
            del observed
        # Interleave both walks. Rotate the order for subsequent replicates.
        order = [512,1024,2048]
        for r in range(rounds):
            for step in order:
                for study,_,_ in JOBS[::(-1 if r%2 else 1)]:
                    d = root/f'{study}-{step}'
                    src = (d/'Late.lean').read_bytes()
                    for phase in ('build','replay'):
                        entry = (study,r+1,step,phase,*measure(d,phase),len(src),sha256(src).hexdigest())
                        print(*entry,flush=True)
                        csvfile.writerow(entry)
                        result.flush()
            order = order[1:] + order[:1]


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--rounds',type=int,default=1,choices=(1,2,3))
    args = p.parse_args()
    main(args.output,args.rounds)
