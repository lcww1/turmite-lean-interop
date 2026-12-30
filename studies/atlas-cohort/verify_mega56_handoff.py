"""Independent numerical replay of three complete late tapes for the long control."""
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from generate_mega56_handoff import FRAME, START, STOP
from generate_octa import HERE, SETTINGS, WORD
from generate_sparse import snapshot
from verify_sparse import run


def compare():
    with (HERE/'frontier256-replay.csv').open() as stream:
        row, = [r for r in csv.DictReader(stream) if r['rule']==WORD]
    if (START,int(row['clock']),STOP)!=(102367232,102375435,102376448):
        raise ValueError('Unexpected clocks')
    clocks = [(START,'at102367232'),(int(row['clock']),'cut 11 (by decide)'),(STOP,'at102376448')]
    lines = ['import Mega56Handoff','open AtlasFrontier.Mega56Handoff TurmiteInterop.SparseReplay',
             SETTINGS]
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE,'c++','-std=c++17','-O3','replay_frontier.cpp','-o',exe)
        for clock,expr in clocks:
            data = subprocess.check_output([exe],input=f'{WORD} {clock}\n'.encode())
            header,_,cells = data.partition(b'\n')
            x,y,h,w,e,s,n = map(int,header.split())
            stride = e-w+1
            if len(cells)!=stride*(n-s+1) or (w,s,stride,n-s+1)!=FRAME:
                raise ValueError(f'Wrong write bounds at {clock}')
            if clock==int(row['clock']):
                if ([x,y,h,w,e,s,n]!=[int(row[k]) for k in 'x y heading west east south north'.split()]
                        or sha256(cells).hexdigest()!=row['rectangle_sha256']):
                    raise ValueError('The independent entrance differs from the stored receipt')
            tape = {(w+i%stride,s+i//stride):v for i,v in enumerate(cells) if v}
            term = snapshot(FRAME,4,(x,y,h),tape,True)
            lines.append(f'example : {expr} = ({term} : Snapshot) := by decide +kernel')
    run(HERE,'lake','env','lean','--stdin',input='\n'.join(lines)+'\n')
    print('Matched all three complete tapes to independent numerical replays. '
          'The bridge from the verified prefix remains open.')


if __name__=='__main__':
    run(HERE,'lake','build','Mega56Handoff')
    compare()
