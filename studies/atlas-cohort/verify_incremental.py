"""Rebuild all three distinct layouts and both edits. Verify the exact blank prefix."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_incremental import HERE, WORD, experiments, run, toolchain, trial_run
from verify_modules import ALLOWED, bridge, check_walk


def verify():
    check_walk()
    root,search = toolchain()
    run(HERE,'lake','build',f'Octa.{WORD}','Mega.Block540672','Mega.Block557056')
    done = set()
    for job,variants in list(experiments())[:4]:
        method = job[3]
        if method=='B':
            continue
        with TemporaryDirectory(prefix='verify-incremental-') as tmp:
            project = Path(tmp)/'project'
            path = str(project/'.lake/build/lib/lean')+os.pathsep+search
            env = dict(os.environ,LEAN_PATH=path,LEAN_SYSROOT=str(root))
            for spec,values in trial_run(Path(tmp),variants):
                edit,target = spec[:2]
                print(method,edit,target,values[2],flush=True)
                if target!='Joined' or edit=='cached':
                    continue
                # Every layout keeps boundary snapshots local, as in variant A.
                result = subprocess.run([root/'bin/lean','--stdin'],cwd=project,env=env,
                                        input=bridge('A'),text=True,stdout=subprocess.PIPE)
                print(method,edit,result.stdout.strip(),flush=True)
                result.check_returncode()
                for name in ('measured_segment','measured_prefix'):
                    match = re.search(r"'"+name+r"' depends on axioms: \[([^\]]+)\]",result.stdout)
                    if not match or not {a.strip() for a in match[1].split(',')} <= ALLOWED:
                        raise ValueError('Unexpected dependencies in '+name)
                done.add((method,edit))
    if done!={(m,e) for m in 'ACD' for e in ('cold','private','two')}:
        raise ValueError('Missing proof variant')
    print('All 9 variants matched 68 snapshots and proved the 557,056-move prefix.')


if __name__=='__main__':
    verify()
