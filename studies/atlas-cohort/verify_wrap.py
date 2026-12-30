"""Numerical boundary test on the wider scan. No new classification is inferred."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_gaps import HERE, INPUT, run

# Loss and gain in passing from the box at T-1 to the box at T.
GAINS = {'LLRRLLLRLRR':1, 'LRRRRLRRRLLRRR':1, 'LLRRLLR':0}


def direct(row):
    word = row['rule']
    t,p,u,v = [int(row[k]) for k in ('T','p','dx','dy')]
    tape = {}
    head,face = 0j,1j
    path = []
    for i in range(t+2*p):
        a = tape.get(head,0)
        if i>=t-1:
            path.append((head,face,a))
        face *= 1j if word[a]=='L' else -1j
        tape[head] = (a+1)%len(word)
        head += face
    delta = complex(u,v)
    def move(s):
        z,h,a = s
        return z+delta,h,a
    if (any(move(path[i])!=path[i+p] for i in range(1,p+1)) or
            move(path[0])[0]!=path[p][0] or move(path[0])==path[p]):
        raise ValueError('Bad observation boundary '+word)
    def hull(window):
        x,y = zip(*[(z.real,z.imag) for z,_,_ in window])
        return tuple(map(int,(min(x),min(y),max(x),max(y))))
    def outside(z,b):
        return not (b[0]<=z.real<=b[2] and b[1]<=z.imag<=b[3])
    boxes = [hull(path[i:i+p]) for i in range(p+2)]
    loss = outside(path[0][0],boxes[1])
    gain = outside(path[p][0],boxes[0])
    if (loss!=GAINS[word] or not gain or
            tuple(a+b for a,b in zip(boxes[0],(u,v,u,v)))!=boxes[p]):
        raise ValueError('Bad wrap '+word)
    runs = 1+sum(a!=b for a,b in zip(boxes[1:p],boxes[2:p+1]))
    print(word,'previous',path[0][0],'last',path[p][0],'bounds',boxes[:2],
          'runs',runs,'bound',1+2*(abs(u)+abs(v)),flush=True)


def audit(full):
    with (HERE/'gap-scan.csv').open() as f:
        rows = list(csv.DictReader(f))
    data = ''.join(' '.join(r[k] for k in ('rule','T','p','dx','dy'))+'\n' for r in rows)
    if sha256(data.encode()).hexdigest()!=INPUT:
        raise ValueError('Changed sample')
    if full:
        with TemporaryDirectory() as d:
            binary = str(Path(d)/'scan')
            run(HERE,'c++','-std=c++17','-O3','-Wall','gap_scan.cpp','-o',binary)
            output = run(HERE,binary,'--wrap',input=data,stdout=subprocess.PIPE).stdout
        results = [s.split(',') for s in output.splitlines()]
        counts = Counter((int(a),int(b),int(c)) for w,a,b,c in results)
        if ([s[0] for s in results]!=[r['rule'] for r in rows] or
                {w:int(a) for w,a,b,_ in results if b=='1'}!=GAINS or
                counts!={(0,0,0):3522,(1,0,1):406,(1,1,1):2,(0,1,1):1}):
            raise ValueError('Changed boundary events')
        print('Loss, gain, change',sorted(counts.items()),flush=True)
    for row in rows:
        if row['rule'] in GAINS:
            direct(row)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scan',action='store_true',help='also replay the 3,931 proposals')
    audit(parser.parse_args().scan)
