"""Generate 17 replay proposals. Lean checks every move, bound and observation."""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

from generate_short62 import batch,candidate
from generate_short38 import partition
from generate_short350 import proof_snapshots
from generate_short700 import inspect,pieces,swept
from generate_short1300 import trace_sections
from balanced_literals import groups,pack_snapshot

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short2000'
STUDY = 'Short2000'


def roster(pilot=False):
    with (HERE/'next-2000000.csv').open() as stream:
        rows = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if len(rows)!=(7 if pilot else 17):
        raise ValueError('Unexpected roster')
    return rows


@lru_cache(maxsize=2)
def inputs(pilot=False):
    return [inspect(r) for r in roster(pilot)]


def split(r):
    # Check large snapshots in bounded groups even when the lag is short.
    return r['p'] not in (78,296)


def single(r):
    # Regular checkpoints are supplemented by every boundary used in a proof.
    stride = 2048
    text,face = candidate(r,STUDY,geometry_fn=swept,stride=stride)
    if split(r):
        text = partition(text,r,threshold=1,width=2)
        text = pieces(text,r,study=STUDY)
        text = text.replace('Pieces.boxes','AtlasFrontier.Short700.Pieces.boxes')
        text = text.replace('(joinChecks ', '(AtlasFrontier.Short38.joinChecks ')
    return proof_snapshots(text,r['T']),face


def divide(rule,grid,row,start,stop,stride):
    """Refine one slow interval without changing the surrounding replay chain."""
    left,bottom,width,_,bits = map(int,grid.split('⟨')[1].split('⟩')[0].split(','))
    point,face,code = row.split('⟨(')[1].split('⟩')[0].replace('),.',':').replace(',0x',':').split(':')
    x,y = map(int,point.split(','))
    names = ('north','east','south','west')
    head,code = names.index(face),int(code,16)
    boards,proofs = [],[]
    if not 0<stride<stop-start or (stop-start)%stride:
        raise ValueError('Uneven split')
    for step in range(start+1,stop+1):
        slot = bits*(x-left+width*(y-bottom))
        colour = (code>>slot) & ((1<<bits)-1)
        code ^= (colour ^ ((colour+1)%len(rule))) << slot
        head = (head+(1 if rule[colour]=='R' else -1))%4
        x += (0,1,0,-1)[head]
        y += (1,0,-1,0)[head]
        if (step-start)%stride==0:
            if step<stop:
                boards.append(pack_snapshot(
                    f'noncomputable def at{step} : Snapshot := ⟨({x},{y}),.{names[head]},0x{code:x}⟩\n'))
            proofs.append(f'theorem mid{step} : grid.Segment (ant band) at{step-stride} at{step} {stride} :=\n'
                          '  Frame.certify (by decide +kernel)\n')
    chain = ' |>.append '.join(f'mid{i}' for i in range(start+stride,stop+1,stride))
    return (''.join(boards+proofs)+
            f'theorem checked{stop} : grid.Segment (ant band) at{start} at{stop} {stop-start} :=\n  {chain}\n')


def fragments(r,source):
    """Emit raw, balanced board literals and independent groups of segment proofs."""
    w = r['rule']
    if not split(r):
        yield TARGET/(w+'.lean'),pack_snapshot(source)
        return
    name = 'Period'+str(r['p'])
    tag = 'AtlasFrontier.'+STUDY+'.'+w
    prefix = source[:source.index('def broad')]
    prefix += 'open AtlasFrontier.Short350.Intervals\nopen AtlasFrontier.Short700.Pieces\n\n'
    footer = '\nend '+tag+'\n'

    def module(suffix,requires,body):
        imports = '\n'.join('import '+STUDY+'.'+name+dep for dep in requires)
        if suffix=='Trace':
            imports += '\nimport Short1300.Join'
        text = prefix.replace('import Short700.Pieces',imports)+body.rstrip()+'\n'+footer
        return TARGET/((name+suffix if suffix else w)+'.lean'),text

    rows = source.splitlines(keepends=True)
    first = next(i for i,r in enumerate(rows) if ': Snapshot :=' in r)
    final = next(i for i,r in enumerate(rows) if r.startswith('theorem boundary'))
    base = ''.join(rows[:first])
    checks,chain,ends = [],[],[]
    start,previous = 'initial',0
    boards = []
    for i in range(first,final):
        row = rows[i]
        if ': Snapshot :=' not in row:
            continue
        boards.append(pack_snapshot(row))
        end = int(row.split('def at',1)[1].split()[0])
        ends.append(end)
        checks.append(f'theorem checked{end} : grid.Segment (ant band) {start} at{end} {end-previous} :=\n'
                      '  Frame.certify (by decide +kernel)\n')
        proof = f'seg{previous}.append checked{end}' if previous else f'checked{end}'
        chain.append(rows[i+1]+'  '+proof+'\n')
        start,previous = 'at'+str(end),end
    if len(checks)!=source.count('theorem seg'):
        raise ValueError('Unmatched checkpoint')
    if r['p']==164:
        # One 2,048-move check is much slower than eight adjacent checks.
        index = ends.index(231424)
        grid = next(row for row in rows if row.startswith('def grid : Frame'))
        point = next(row for row in rows if 'def at229376 : Snapshot' in row)
        checks[index] = divide(w,grid,point,ends[index-1],ends[index],256)
    # Split the declarations as well as the proofs for large frames.
    chunks = groups(boards,overhead=len((base+footer).encode()))
    prior = None
    for i,chunk in enumerate(chunks):
        label = 'Data' if i==len(chunks)-1 else ('Early'+(str(i) if i else ''))
        if prior:
            yield module(label,[prior],''.join(chunk))
        else:
            yield TARGET/(name+label+'.lean'),base+''.join(chunk)+footer
        prior = label
    parts = []
    for i in range(0,len(checks),64):
        section = 'Part'+str(len(parts)).zfill(2)
        parts.append(section)
        yield module(section,['Data'],'\n'.join(checks[i:i+64]))
    body = ''.join(rows[final:])
    a = body.index('theorem testparts0')
    b = body.index('theorem traced')
    c = body.index('theorem guarded')
    d = body.index('theorem evidence')
    yield module('Windows',['Data'],body[a:b])
    guard = '(AtlasFrontier.Short350.Pieces.safe claim broad sites ∘ Prod.fst)'
    tests = body[a:body.index('theorem testplan0')]
    tests = tests.replace('testparts','guardedPieces').replace('.all valid','.all '+guard)
    minimum = tests+body[c:d].replace('  by decide +kernel',
        '  by rw [AtlasFrontier.Short700.Pieces.boxes,List.all_map]\n     exact guardedPieces',1)
    yield module('Minimum',['Data'],minimum)
    yield module('Replay',parts,'\n'.join(chain)+'\n'+body[:a])
    yield module('Trace',['Replay'],trace_sections(source,ends))
    yield module('', ['Trace','Windows','Minimum'],body[d:body.index('end '+tag)])


def batch_source(group,j):
    module = batch(group,j,STUDY)
    for r,_ in group:
        if not split(r):
            continue
        start,stop = 'namespace '+r['rule']+'\n','end '+r['rule']
        header,rest = module.split(start)
        contract,rest = rest.split(stop,1)
        contract = contract.split('    (by decide +kernel)')[0].replace(
            'record (xs := path) proved','Short350.Pieces.record evidence')
        module = header+start+contract+stop+rest
    return module


CUTS = [0,2,5,7,10,13,15,17]


def files(pilot=False):
    rows = inputs(pilot)
    for j,(i,stop) in enumerate(zip(CUTS,CUTS[1:]),1):
        if stop>len(rows):
            break
        group = []
        for r in rows[i:stop]:
            text,face = single(r)
            group.append((r,face))
            yield from fragments(r,text)
        yield TARGET/f'Batch{j}.lean',batch_source(group,j)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    args = parser.parse_args()
    TARGET.mkdir(exist_ok=True)
    for dest,text in files(args.pilot):
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
