"""Compare the three encodings on all 36 walks whose optimal layouts use a patch.

Six groups of six in roster order, one per permutation of the methods.
Each timed module imports the same checked seeds and creates six Extended
records. Shared names replace only repeated nonzero tile literals within
one spelling. A single pass is descriptive and has no statistical model.
"""
import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
from itertools import permutations
import math
import os
from pathlib import Path
import re
import subprocess
import sys

from benchmark_sparse import measure, run
from generate_576 import HERE, boundaries, selected

METHODS = ('full','mixed','shared')
FIELDS = ('group order method source_sha256 source_bytes olean_bytes '
          'check_s check_rss_bytes replay_s replay_rss_bytes').split()


def source(group, method):
    lines = ['import Frontier576.Seeds', 'import Frontier576.Extended',
             'namespace AtlasFrontier.Short.Through576', 'open TurmiteInterop.CheckpointReplay',
             'set_option maxRecDepth 65536', 'set_option maxHeartbeats 64000000',
             'set_option Elab.async false']
    for w in group:
        _, _, mixed, full = boundaries(w)
        raw = ',\n     '.join('Checkpoint.full '+f for f in full)
        parts = mixed if method=='mixed' else ['Checkpoint.full '+f for f in full]
        data = ',\n     '.join(parts)
        if method=='shared':
            values = Counter(re.findall('0x[0-9a-f]+',raw))
            refs = {v:f'v{w}_{i}' for i,(v,n) in enumerate(values.items()) if n>1 and int(v,16)}
            for v,name in refs.items():
                lines.append(f'def {name} : Nat := {v}')
            data = re.sub('0x[0-9a-f]+',lambda m:refs.get(m[0],m[0]),raw)
            reverse = {name:v for v,name in refs.items()}
            if re.sub(r'v[LR]+_[0-9]+',lambda m:reverse[m[0]],data)!=raw:
                raise ValueError('Sharing changed the snapshot')
        lines += [f'def ext{w} : Extended :=', f'  ⟨seed{w},',
                  '    ['+data+'],rfl,by decide +kernel⟩']
    return '\n'.join(lines+['end AtlasFrontier.Short.Through576',''])


def jobs():
    words = [r['rule'] for r in selected() if not all(boundaries(r['rule'])[1])]
    if len(words)!=36:
        raise ValueError('Expected 36 spellings with patches')
    for i,order in enumerate(permutations(METHODS)):
        for j,method in enumerate(order):
            text = source(words[6*i:6*i+6],method)
            raw = text.encode()
            yield (i+1,j+1,method,sha256(raw).hexdigest(),len(raw)),text


def compare(path):
    with path.open() as f:
        reader = csv.DictReader(f)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Wrong header')
        rows = list(reader)
    totals, times = defaultdict(Counter), defaultdict(dict)
    for r,(spec,_) in zip(rows,jobs(),strict=True):
        if None in r or tuple(r[k] for k in FIELDS[:5]) != tuple(map(str,spec)):
            raise ValueError('Changed experiment or source digest')
        if not all(math.isfinite(float(r[k])) and float(r[k])>0 for k in FIELDS[5:]):
            raise ValueError('Invalid measurement')
        for k in ('source_bytes','olean_bytes','check_s','replay_s'):
            totals[r['method']][k] += float(r[k])
        times[r['group']][r['method']] = float(r['check_s'])+float(r['replay_s'])
    for method in METHODS:
        s=totals[method]
        print(f"{method} {s['source_bytes']:,.0f} {s['olean_bytes']:,.0f} "
              f"{s['check_s']:.3f} {s['replay_s']:.3f} {s['check_s']+s['replay_s']:.3f}")
    print('Groups with least combined wall time',Counter(min(t,key=t.get) for t in times.values()))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--input',type=Path,default=HERE/'benchmark-576.csv',help='summarize an existing CSV')
    group.add_argument('--run', action='store_true', help='time fresh processes and write CSV to stdout')
    args=parser.parse_args()
    if not args.run:
        compare(args.input)
        return
    os.environ.setdefault('LEAN_NUM_THREADS','2')
    run(HERE,'lake','build','Frontier576.Seeds','Frontier576.Extended',stdout=sys.stderr)
    def setting(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    lean_path, toolchain = setting('LEAN_PATH'),Path(setting('LEAN_SYSROOT'))/'bin'
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,text in jobs():
        writer.writerow((*spec,*measure(toolchain,lean_path,text)))
        sys.stdout.flush()


if __name__=='__main__':
    main()
