"""Build and replay one independent quarter of the 10,092,544-move bridge.

Every component starts from a specified state. Only Mega100 composes the
checks with the earlier blank orbit and verifies the padding at both exits.
"""
import argparse
from bisect import bisect_right
from itertools import pairwise
import re

from verify_sparse import HERE, check_axioms, run


# Commit to the clocks independently of the certificate generator.
WORD = 'LLRRRRLRRLRLRLRR'
START, STOP = 92274688, 102367232
EXITS = (92794292, 95313813)
NAMESPACE = 'AtlasFrontier.Mega100.'+WORD


def partition():
    parts = [[] for _ in range(4)]
    times = sorted({*range(START,STOP+1,16384),*EXITS})
    folder = HERE / 'Mega100'
    expected = [f'Block{t}' for t in times[1:]]
    imports = re.findall(r'^import Mega100\.(Block\d+)$',
                         (folder/(WORD+'.lean')).read_text(), re.M)
    if imports != expected or {f.stem for f in folder.glob('Block*.lean')} != set(expected):
        raise ValueError('Unexpected bridge block list')
    for start,stop in pairwise(times):
        # Keep both halves of a physical frame exit in the same batch.
        i = (start-START)//(154*16384)
        box = ('grid0','grid1','grid')[bisect_right(EXITS,start)]
        source = ('after' if start in EXITS else 'at')+str(start)
        typ = f'Mega88.Guarded Mega88.window88 {box} (ant band) {source} at{stop} {stop-start}'
        file = folder / f'Block{stop}.lean'
        s = file.read_text()
        if (re.findall('^import (.*)$',s,re.M)!=['Mega100.Shared'] or
            f'theorem block{stop} : {typ} :=' not in s):
            raise ValueError(f'Wrong guard, interval or import in {file}')
        parts[i].append((start,stop,typ))
    if (len(expected)!=618 or times[0]!=92274688 or times[-1]!=102367232 or
        any(sum(b-a for a,b,_ in part)!=2523136 for part in parts)):
        raise ValueError('Bridge coverage changed')
    return parts


def audit(rows):
    modules = [f'Mega100.Block{b}' for _,b,_ in rows]
    run(HERE,'lake','build',*modules)
    for i in range(0,len(rows),12):
        group = rows[i:i+12]
        tests = (f'namespace {NAMESPACE}\nopen TurmiteInterop TurmiteInterop.SparseReplay\n'
                 f'open TurmiteLean.Highways.Frontier.{WORD} (band)\n'
                 'set_option autoImplicit false\n')
        for _,b,typ in group:
            tests += f'example : {typ} := block{b}\n'
        tests += f'end {NAMESPACE}\n'
        imports = modules[i:i+12]
        check_axioms(HERE,imports,[NAMESPACE+'.block'+str(b) for _,b,_ in group],tests)
        run(HERE,'lake','env','leanchecker','--verbose',*imports)
    print('Checked',len(rows),'conditional segments against their imports.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    opt = parser.add_mutually_exclusive_group(required=True)
    opt.add_argument('--plan',action='store_true',help='inspect coverage only')
    opt.add_argument('--quarter',type=int,choices=(1,2,3,4))
    opt.add_argument('--pilot',action='store_true',help='check the first, last and four exit pieces')
    args = parser.parse_args()
    parts = partition()
    for i,part in enumerate(parts,1):
        print('Quarter',i,'from',part[0][0],'to',part[-1][1],len(part),'modules',flush=True)
    if args.pilot:
        audit([row for part in parts for row in part
               if row[0] in (START,*EXITS) or row[1] in (STOP,*EXITS)])
    elif args.quarter:
        audit(parts[args.quarter-1])
