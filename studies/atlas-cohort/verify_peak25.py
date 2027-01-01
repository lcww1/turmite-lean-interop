"""Check the reusable lemmas, conditional schedule, nine site lists and short prefix."""
import argparse
from collections import defaultdict
from io import StringIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from generate_peak25 import CASE, data, opening
from scan_waits import encode, fields, read, require, simulate
from verify_frontier import HERE, check_axioms, run


def export(text):
    first,marks,inside,tips = {},set(),set(),{}
    gaps,sites = defaultdict(list),defaultdict(set)
    for row in text.splitlines():
        kind,*rest = row.split(',')
        args = tuple(map(int,rest))
        if kind=='first':
            m,t = args
            require(m not in first,row)
            first[m] = t
        elif kind=='gap':
            m,a,b = args
            gaps[m].append((a,b))
        elif kind=='mark':
            marks.add(args)
        elif kind=='inner':
            inside.add(args)
        elif kind=='start':
            i,x,y = args
            require(i not in tips,row)
            tips[i] = x,y
        else:
            require(kind=='site',row)
            i,x,y = args
            sites[i].add((x,y))
    return first,gaps,marks,inside,tips,sites


def compare(text):
    first,gaps,marks,inside,tips,sites = export(text)
    with TemporaryDirectory() as tmp:
        result = simulate(Path(tmp),'gap_blank',' '.join(map(str,CASE))+'\n','--field')
    f, = fields(StringIO(result))
    for m,runs in f.gaps.items():
        n = min(m,87)
        require(runs==[(0,first[n])]+gaps[n],(m,runs))
    require(len(first)==87 and len(marks)==20 and len(inside)==4 and
            not marks & inside and len(tips)==len(sites)==522,'sizes')
    peaks = [r for r in read('waits-intervals.csv') if r['rule']==f.word and r['count']=='25']
    require(len(peaks)==9 and [i for r in peaks for i in range(int(r['lo']),int(r['stop']))]
            ==sorted(tips)==sorted(sites),'peak offsets')
    for row in peaks:
        require(row['interrupted']==' '.join(map(str,range(62,87))),row)
        for i in range(int(row['lo']),int(row['stop'])):
            x,_,_,y = f.box(i)
            require(tips[i]==(y+61*2,x),i)
            require(encode(sites[i])==row['shared']==row['with_waits'],i)
            require(sites[i]<=marks|inside and sites[i]&marks,i)
    print('The 87 representative schedules and all 522 peak site lists match the survey.')


def audit():
    base = 'AtlasFrontier.LastFailure.'
    general = 'original inside_regular witness_iff nested reduce extend regroup terminal universal_iff'
    local = ('Opening.replay primitive evidence arrival_iff solver verified certificate interval_bounds '
             'listed multiples fixed schedule interruptions first_peak maximum peak_size following '
             'first_fails each_offset every_overlap failure_range collapse footprint match_iff cells_checked bounded possible exact_sites '
             'persistent_mark at_each changeover middle no_fixed')
    check_axioms(HERE,['Peak25'],[base+'GapBlank.'+n for n in general.split()] +
                 [base+'Peak25.'+n for n in local.split()])
    compare(run(HERE,'lake','env','lean','--run','Peak25Export.lean',stdout=subprocess.PIPE).stdout)


def replay():
    modules = ['GapBlank.Shared','GapBlank.Terminal','GapBlank.First']+[
        'Peak25.'+p.stem for p in sorted((HERE/'Peak25').glob('*.lean'))]+['Peak25']
    for name in modules:
        script = f'import LeanChecker\nopen Lean\n#eval replayFromImports `{name}\n'
        run(HERE,'lake','env','lean','--stdin',input=script)
        print('Replayed',name,flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true',help='recheck the new modules against their imports')
    parser.add_argument('--input',action='store_true',help='also regenerate the numerical entrance')
    args = parser.parse_args()
    run(HERE,'lake','build','Peak25')
    audit()
    require(opening().encode()==(HERE/'Peak25/Opening.lean').read_bytes(),'opening replay')
    if args.input:
        require(data().encode()==(HERE/'Peak25/Data.lean').read_bytes(),'numerical entrance')
    if args.replay:
        replay()
