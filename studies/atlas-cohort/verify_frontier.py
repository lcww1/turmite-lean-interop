"""Verify the frontier cohort. Numerical replay cannot discharge a Lean premise."""
import argparse
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re
import runpy
import subprocess
import sys
from generate_frontier import PAIR, generated, inventory
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from audit import check_axioms, run

csv.field_size_limit(16 * 1024 * 1024)
FRONTIER = inventory()
CASES = (*PAIR, *(r['rule'] for r in FRONTIER if r['outcome']=='rigid' and r['rule'] != PAIR[1]))


def packed_code(row):
    """Decode the decimal board in small chunks without changing Python's digit limit."""
    slots = int(row['width'])*int(row['height'])
    data = row['code']
    if isinstance(data, int):
        code = data  # In-memory mutation tests.
    else:
        if len(data)>3*slots or not data.isascii() or not data.isdecimal():
            raise ValueError('Invalid packed board text')
        code = 0
        for i in range(0,len(data),512):
            block = data[i:i+512]
            code = code * 10**len(block) + int(block)
    if code<0 or code.bit_length()>8*slots:
        raise ValueError('Packed board exceeds panel')
    return code


def check_entry(row, raw, *, prefix_frame=None):
    """Check the pose and the forward-ray scope of Zone.Entry on the replayed tape."""
    w = row['rule']
    def values(names):
        return [int(row[k]) for k in names.split()]
    header, _, tape = raw.partition(b'\n')
    x, y, heading, left, right, bottom, top = map(int, header.split())
    stride = right - left + 1
    if stride <= 0 or top < bottom or len(tape) != stride*(top-bottom+1):
        raise ValueError('Incomplete replay tape')
    if [x, y, heading] != values('x y heading'):
        raise ValueError(f'{w} entrance pose differs')
    west, south, width, height, mask, dx, dy = values('west south width height mask dx dy')
    code = packed_code(row)
    if (dx, dy) == (0, 0) or not 0 < mask < (1 << (width*height)):
        raise ValueError('Invalid ray inputs')
    # The union of the write rectangle and packed panel lies in this box.
    # A ray starts inside. After its first exit a monotone coordinate
    # remains outside forever. Both fields are zero there.
    xmin, xmax = min(west, left), max(west+width-1, right)
    ymin, ymax = min(south, bottom), max(south+height-1, top)
    # Some schedules also enclose a reusable prefix frame in the ray window.
    # Compute the exact union independently. The tape still uses write bounds.
    if prefix_frame is not None:
        x0,y0,nx,ny = prefix_frame
        if nx<=0 or ny<=0:
            raise ValueError('Empty prefix frame')
        xmin,xmax = min(x0,xmin),max(x0+nx-1,xmax)
        ymin,ymax = min(y0,ymin),max(y0+ny-1,ymax)
    if values('xmin ymin spanx spany') != [xmin, ymin, xmax-xmin+1, ymax-ymin+1]:
        raise ValueError('Lean rectangle differs from expected bounds')
    checked = []
    for slot in range(width*height):
        if not ((mask >> slot) & 1):
            continue
        i, j = west+slot%width, south+slot//width
        while xmin <= i <= xmax and ymin <= j <= ymax:
            actual = tape[i-left+stride*(j-bottom)] if left <= i <= right and bottom <= j <= top else 0
            packed = 0
            if west <= i < west+width and south <= j < south+height:
                index = i-west+width*(j-south)
                packed = ((code >> (8*index)) & 255) % len(w)
            if actual != packed:
                raise ValueError(f'{w} ray mismatch at {(i,j)}: {actual} vs {packed}')
            checked.append((i, j))
            i += dx
            j += dy
    if '|'.join(f'{i}:{j}' for i,j in checked) != row['targets']:
        raise ValueError('Reconstructed comparisons differ from Lean in order or content')
    return (w, int(row['clock']), x, y, heading, left, right, bottom, top,
            mask.bit_count(), len(checked), len(set(checked)), sha256(tape).hexdigest())


# SHA-256 from turmite-highway-atlas at 538579ebb13f1449365c057ee58bd7f2aa61fea6.
PINNED = {
    'Physical': '468ca01972ffe5dd984ee1219f3642e634af64ba87f2a953d6c804eafb8926a2',
    'WordWalker': 'cea7e5b6aa0f0f0304361d833c7c709ab74108f97e54fd640e0b2ed48300f535',
    'Propagation': '692be868435d32ed786ec4bc5ca737bdd3c58d52caa4a923600fa9b61ea0b12d',
    'LLRRLLRLLLLR': '74f977a85f2dcd3accab138bb35d162995229fe90d0b0ecfba1adb957cfa451e',
    'LLLRLLRRRLRR': '4ae1ea37ae3c1f313ee98940152a8b285b5578434532d4711c32c7e858bf1991',
}
SURVEY = HERE.parent/'primitive-highways/survey/results.csv'
RECEIPT = HERE/'frontier-replay.csv'
LABELS = ('rule,clock,x,y,heading,west,east,south,north,rays,comparisons,'
          'distinct_sites,rectangle_sha256').split(',')


def sources():
    upstream = runpy.run_path(str(HERE.parent/'diagonal-highways/proofs/scripts/verify.py'))
    upstream['check_sources'](False)
    if sha256(SURVEY.read_bytes()).hexdigest() != '01707a12d996f540f6257b07fd8e03b94c19ee7e4673d6bb711a2c211eca0082':
        raise ValueError('Unexpected survey revision')
    if sha256((HERE/'frontier-words.txt').read_bytes()).hexdigest() != '964d70165e8b3cdaa489326fe218bd6910e90caab38eda51c5e3d8ae99a57702':
        raise ValueError('Unexpected list of Atlas case files')
    if len({r['rule'] for r in FRONTIER}) != 886 or len(CASES) != 20:
        raise ValueError('Unexpected cohort size')
    with (HERE/'frontier-sources.csv').open() as stream:
        pins = {r['case']:r['sha256'] for r in csv.DictReader(stream)}
    if pins.keys() != set(CASES[2:]):
        raise ValueError('Source roster mismatch')
    for path,text in generated(FRONTIER):
        if path.read_text() != text:
            raise ValueError(f'{path.name} differs from regenerated proof inputs')
    atlas = HERE/'Frontier/Atlas'
    contents = (atlas/'Propagation.lean').read_text()
    physical, _, body = contents.partition('\n')
    prefix = '#print axioms TurmiteLean.Highways.Frontier.'
    original = {
        'WordWalker': upstream['original_bytes']('Upstream/TurmiteLean/Highways/WordWalker.lean'),
        'Physical': (physical+'\n').encode(),
        'Propagation': ('import Physical\n'+body+prefix+'Zone.certify\n').encode(),
    }
    for w in CASES:
        case = (atlas/(w+'.lean')).read_text().replace(
            'import Frontier.Atlas.Propagation\n', 'import Propagation\n', 1)
        original[w] = (case+prefix+w+'.prepared\n'+prefix+w+'.blank_if_entry\n').encode()
    if {k: sha256(v).hexdigest() for k,v in original.items()} != (PINNED | pins):
        raise ValueError('Atlas port differs from pinned originals')
    for f in [*HERE.glob('Frontier*.lean'), *(HERE/'Frontier').rglob('*.lean'),
              HERE/'Cohort/Primitive.lean', *(ROOT/'TurmiteInterop').glob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Recovered 20 case files, propagation, physical import and walker.')


def audit():
    checks = {
        'TurmiteInterop.Itinerary': 'pullback_translation copyLimit_bound checkLeast_sound '
                                    'Plan.visit_count Plan.minimum_of_check',
        'TurmiteInterop.Itinerary.Grouped': 'runs_sound merge_perm sort_perm sound',
        'AtlasCohort': 'primitive_iff',
        'TurmiteLean.Highways.Frontier.Zone': 'certify',
        'AtlasFrontier': 'departures_eq physical actual_block translation Evidence.classify '
                         'Evidence.prepared Evidence.blank Window.cover Window.entry_iff '
                         'Record.panel Record.from_blank census primitive rigid flexible '
                         'cutoffs finite_check finite_classification',
    }
    for w in CASES:
        checks['TurmiteLean.Highways.Frontier.'+w] = 'continuation prepared blank_if_entry'
        checks['AtlasFrontier.'+w] = ('literal evidence panel from_blank cutoff finite_entrance'
                                      if w in PAIR else 'evidence')
    names = [ns+'.'+n for ns,items in checks.items() for n in items.split()]
    guide = (ROOT/'docs/LeastTranslation.md').read_text()
    snippets = re.findall(r'```lean\n(.*?)```', guide, re.S)
    if len(snippets) != 2:
        raise ValueError('Expected two Lean examples')
    for snippet in snippets:
        run(HERE, 'lake','env','lean','--stdin', input=snippet)
    check_axioms(HERE, ['Frontier.Windows'], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


def inputs():
    text = run(HERE, 'lake','env','lean','--run','FrontierExport.lean', stdout=subprocess.PIPE).stdout
    rows = list(csv.DictReader(StringIO(text)))
    if tuple(r['rule'] for r in rows) != CASES:
        raise ValueError('Unexpected case list')
    with SURVEY.open() as stream:
        survey = {row['rule']: row for row in csv.DictReader(stream)}
    for r in rows:
        if any(r[k] != v for k,v in survey[r['rule']].items()):
            raise ValueError('Survey differs for '+r['rule'])
    if set(CASES[1:]) != {r['rule'] for r in FRONTIER if r['outcome']=='rigid'}:
        raise ValueError('Rigid subgroup membership differs')
    print('Matched all nine survey fields for all 19 rigid cases and the flexible control.')
    return rows


def check_receipt(rows, receipt=RECEIPT):
    with receipt.open() as stream:
        records = list(csv.DictReader(stream))
    if [r['rule'] for r in records] != [r['rule'] for r in rows]:
        raise ValueError('Receipt roster changed')
    for row, record in zip(rows, records):
        targets = row['targets'].split('|')
        if (any(record[k] != row[k] for k in ('rule','clock','x','y','heading'))
                or int(record['rays']) != int(row['mask']).bit_count()
                or int(record['comparisons']) != len(targets)
                or int(record['distinct_sites']) != len(set(targets))):
            raise ValueError('Unexpected replay summary for '+row['rule'])
        for lo,hi,start,size in [('west','east','xmin','spanx'), ('south','north','ymin','spany')]:
            if not int(row[start]) <= int(record[lo]) <= int(record[hi]) < int(row[start])+int(row[size]):
                raise ValueError('Write bounds exceed window for '+row['rule'])
    print('Checked the stored replay summaries against the Lean export.')


def replay(rows, full, receipt=RECEIPT, sample=PAIR, tapes=None, *, prefix_frame=None):
    with receipt.open() as stream:
        records = {r['rule']:r for r in csv.DictReader(stream)}
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        if not tapes:
            run(HERE, 'c++','-std=c++17','-O3','-Wall','-Wextra','-pedantic','replay_frontier.cpp','-o',exe)
        for row in rows:
            w = row['rule']
            if not full and w not in sample:
                continue
            if tapes:
                raw = (tapes/(w+'.tape')).read_bytes()
            else:
                raw = subprocess.check_output([exe], input=f"{w} {row['clock']}\n".encode())
            result = check_entry(row, raw, prefix_frame=prefix_frame)
            if dict(zip(LABELS, map(str,result))) != records[w]:
                raise ValueError('Replay receipt changed for '+w)
            print(f"{w} matched at {row['clock']} moves on {result[9]} rays "
                  f"with {result[10]} comparisons at {result[11]} distinct sites.")
            # A changed byte at one flagged site must be detected.
            mask = int(row['mask'])
            i = (mask & -mask).bit_length()-1
            changed = packed_code(row) ^ (1 << (8*i))
            try:
                check_entry(dict(row, code=changed), raw, prefix_frame=prefix_frame)
            except ValueError as e:
                if 'ray mismatch' not in str(e):
                    raise
            else:
                raise ValueError('Corrupt entrance passed for '+w)
        print('Numerical entrances reproduced. The Lean blank results remain conditional.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='also replay the full kernel import closure')
    parser.add_argument('--replay', action='store_true', help='also rerun both numerical blank walks with C++17')
    parser.add_argument('--all-replays', action='store_true', help='rerun all 20 blank walks (40.84 billion moves)')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake', 'build', 'Frontier.Windows','Frontier.Export')
    audit()
    rows = inputs()
    check_receipt(rows)
    if args.replay or args.all_replays:
        replay(rows, args.all_replays)
    if args.fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Frontier.Windows')
        print('Fresh replay passed.')
