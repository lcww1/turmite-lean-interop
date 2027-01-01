"""Generate the eight uninterrupted replays for the standard group. Lean checks every move, bound and observation."""
import argparse
import csv
from functools import lru_cache
from pathlib import Path

from generate_short62 import batch,candidate
from generate_short38 import partition
from generate_short350 import proof_snapshots
from generate_short700 import inspect,pieces,swept
from generate_short1300 import trace_sections
from generate_short2000 import divide
from balanced_literals import groups,pack_snapshot

HERE = Path(__file__).resolve().parent
TARGET = HERE/'Short4000'
STUDY = 'Short4000'


def roster(pilot=False):
    with (HERE/'next-4000000.csv').open() as stream:
        rows = [r for r in csv.DictReader(stream)
                if r['group']=='first' or (not pilot and r['group']=='next')]
    if len(rows)!=(3 if pilot else 8) or any(r['gaps']!='0' for r in rows):
        raise ValueError('Unexpected roster')
    return rows


@lru_cache(maxsize=2)
def inputs(pilot=False):
    return [inspect(r) for r in roster(pilot)]


def single(r):
    # Regular checkpoints are supplemented by every boundary used in a proof.
    stride = 2048
    text,face = candidate(r,STUDY,geometry_fn=swept,stride=stride)
    text = partition(text,r,threshold=1,width=2)
    text = pieces(text,r,study=STUDY)
    text = text.replace('Pieces.boxes','AtlasFrontier.Short700.Pieces.boxes')
    text = text.replace('(joinChecks ', '(AtlasFrontier.Short38.joinChecks ')
    return proof_snapshots(text,r['T']),face


def fragments(r,source):
    """Emit raw, balanced board literals and independent groups of segment proofs."""
    w = r['rule']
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
    # Keep the original endpoints of unusually slow 2,048-move checks.
    # Certify eight adjacent 256-move subintervals at each location.
    repairs={1962:(1171456,2031616),834:(1345536,1378304)}
    if r['p'] in repairs:
        grid = next(row for row in rows if row.startswith('def grid : Frame'))
        for stop in repairs[r['p']]:
            index = ends.index(stop)
            point = next(row for row in rows if f'def at{stop-2048} : Snapshot' in row)
            checks[index] = divide(w,grid,point,ends[index-1],stop,256)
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
        start,stop = 'namespace '+r['rule']+'\n','end '+r['rule']
        header,rest = module.split(start)
        contract,rest = rest.split(stop,1)
        contract = contract.split('    (by decide +kernel)')[0].replace(
            'record (xs := path) proved','Short350.Pieces.record evidence')
        module = header+start+contract+stop+rest
    return module


CUTS = [0,1,2,3,5,6,8]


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
