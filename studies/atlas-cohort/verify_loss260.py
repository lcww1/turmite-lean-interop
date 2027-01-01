"""Audit conditional removal, the 35 lag rows and all 728 site/start pairs."""
import argparse
from collections import Counter, defaultdict
from io import StringIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from generate_loss260 import CASE, DEST, boundary, data
from loss260 import payload, box
from scan_waits import encode, fields, read, require, simulate
from verify_frontier import HERE, check_axioms, run


def compare(text,board=None):
    first,marks,inside = {},[],[]
    gaps,sites = defaultdict(list),defaultdict(dict)
    counts,overlaps = Counter(),{}
    for row in text.splitlines():
        kind,*rest = row.split(',')
        if kind=='overlap':
            i,status,active = rest
            require(int(i) not in overlaps,row)
            overlaps[int(i)] = status,active
            continue
        args = tuple(map(int,rest))
        if kind=='first':
            m,t = args
            require(m not in first,row)
            first[m] = t
        elif kind=='gap':
            m,a,b = args
            gaps[m].append((a,b))
        elif kind in ('mark','inner'):
            require(len(args)==2,row)
            (marks if kind=='mark' else inside).append(args)
        else:
            i,x,y,m = args
            require(kind in ('equal','outside') and (x,y) not in sites[i],row)
            sites[i][x,y] = (m,kind)
            counts[kind] += 1
    with TemporaryDirectory() as tmp:
        result = simulate(Path(tmp),'gap_blank',' '.join(map(str,CASE))+'\n','--field')
    f, = fields(StringIO(result))
    require(marks==boundary(f.cells) and len(set(inside))==len(inside)==8 and
            not set(marks)&set(inside) and all(f.cells.get(z) for z in inside),'marks')
    if board is not None:
        require(all(board.get(z)==f.cells[z] for z in marks+inside),'entrance phases')
    require(list(first)==list(range(1,36)) and gaps.keys()<=first.keys(),'schedule keys')
    for m,runs in f.gaps.items():
        key = min(m,35)
        require(runs==[(0,first[key])]+gaps[key],(m,runs))
    data = payload()
    require(data['clock']==f.t and data['word']==f.word,'reader identity')
    for i in range(959,1219):
        a,b,u,v = f.box(i)
        for n in (15,16,17 if i<965 else 19):
            require(box(i,n)==(a,b,u+2*(n-1),v+2*(n-1)),(i,n))
    rows = [r for r in read('waits-intervals.csv') if r['rule']==f.word]
    lost = [r for r in rows if r['shared'] and not r['with_waits']]
    expected = {}
    for r in rows:
        status = 'empty' if not r['shared'] else 'lost' if not r['with_waits'] else 'same'
        if status=='same':
            require(r['shared']==r['with_waits'],r)
        if r['count']=='8':
            require(r['shared']=='-66:283' and status=='same',r)
        for i in range(int(r['lo']),int(r['stop'])):
            require(i not in expected and (r['count']=='8')==(5443<=i<5447),i)
            expected[i] = status,r['interrupted']
    require(overlaps==expected and len(expected)==4524,'overlaps')
    require(Counter(status for status,_ in overlaps.values())==
            {'empty':286,'lost':260,'same':3978},'overlap counts')
    require(len(lost)==3 and [i for r in lost for i in range(int(r['lo']),int(r['stop']))]
            ==sorted(sites)==list(range(959,1219)),'loss offsets')
    require(counts=={'equal':364,'outside':364},counts)
    for row in lost:
        require(row['interrupted']=='15 16',row)
        for i in range(int(row['lo']),int(row['stop'])):
            require(encode(sites[i])==row['shared'],i)
            why = ' '.join(f'{x}:{y}:{n}:{reason}' for (x,y),(n,reason) in sorted(sites[i].items()))
            require(why==row['rejections'],i)
            for z,out in sites[i].items():
                require(all(not f.why(f.box(i),m,z) for m in (15,16)) and f.reject(i,z)==out,(i,z))
    print('All 35 schedule rows, 28 marks, 4,524 overlaps, 260 loss offsets and 728 rejections agree.')


def audit(board=None):
    base = 'AtlasFrontier.LastFailure.'
    general = ['Diagonal.Tail.envelope','Diagonal.Edges.copy_bounds']
    local = ('primitive arrival_iff solver any_lag schedule interruptions common_iff '
             'remains isolated strips sites_iff survivor waiting mechanisms removed '
             'loss_iff exact_times extra_iff exact_sites simultaneous counts both_iff first_rejection physical proposed '
             'overlaps before after unchanged maximum peak_site complete census')
    check_axioms(HERE,['Lost260'],[base+n for n in general]+
                 [base+'Lost260.'+n for n in local.split()])
    compare(run(HERE,'lake','env','lean','--run','Lost260Export.lean',stdout=subprocess.PIPE).stdout,board)
def replay():
    modules = ['GapBlank.Envelope','GapBlank.Peak']+[
        'Lost260.'+p.stem for p in sorted((HERE/'Lost260').glob('*.lean'))]+['Lost260']
    for name in modules:
        script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
        run(HERE,'lake','env','lean','--stdin',input=script)
        print('Replayed',name,flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true',help='recheck the new modules against their imports')
    parser.add_argument('--input',action='store_true',help='also regenerate the numerical entrance')
    args = parser.parse_args()
    run(HERE,'lake','build','Lost260')
    board = None
    if args.input:
        from generate_profiles import run as simulate_blank
        observed = simulate_blank(*CASE[:3])
        require(data(observed).encode()==DEST.read_bytes(),'numerical entrance')
        board = observed[1]
    audit(board)
    if args.replay:
        replay()
