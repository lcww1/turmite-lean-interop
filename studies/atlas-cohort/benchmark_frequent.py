"""Compare direct and frequent-source proofs on all eligible words through lag 1,124.

Use python3 -B benchmark_frequent.py --run > /tmp/frequent.csv on macOS or
Linux for a fresh set of measurements. Use --input /tmp/frequent.csv to
regenerate the timed sources, check the record and report the results.
Without flags, check the stored run. See FREQUENT.md for the design.
"""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys

from benchmark_interval import BITS, BOX, HERE, STEP, STOP, WIDTH, events, expand, variants
from benchmark_sparse import measure, run
from generate_frontier import inventory

CUTOFF = 16
REPEATS = 6
SEED = 'frontier1124-frequent-v1'
METHODS = ('direct', 'restricted')
META = ('round order rule period method start end moves intervals sources translations '
        'source_sha256 source_bytes').split()
ENV = 'platform cpu_count lean_version python_version lean_threads'.split()
MEASURE = 'olean_bytes check_s check_rss_bytes replay_s replay_rss_bytes'.split()
FIELDS = META + ENV + ['utc_start', 'load1_start'] + MEASURE + ['load1_end']


def screen():
    """Inspect every available frontier row at the same physical horizon."""
    if (STEP, STOP, WIDTH, BITS, BOX) != (256, 8192, 16, 4, (-40,-40,80,80)):
        raise ValueError('Changed interval geometry')
    found = {}
    totals = Counter()
    roster = inventory()
    if len({r['rule'] for r in roster}) != 886 or len(roster) != 886:
        raise ValueError('Unexpected inventory')
    for r in roster:
        w, p = r['rule'], int(r['period'])
        if p > 1124:
            continue
        cohort = 726 if p <= 726 else 876 if p <= 876 else 1124
        totals[cohort, 'words'] += 1
        _, seeds, targets = events(w)
        counts = Counter(hit[0] for hit in targets.values())
        if set(counts) != set(seeds):
            raise ValueError('Unreferenced source for '+w)
        eligible = sorted((u, v) for u,v in counts.items() if v >= CUTOFF)
        if eligible:
            uses = sum(v for _,v in eligible)
            if any(len(seeds[u]) != 4 for u,_ in eligible):
                raise ValueError('Changed footprint for '+w)
            found[w] = (p, len(eligible), uses)
            totals[cohort, 'eligible'] += 1
            totals[cohort, 'sources'] += len(eligible)
            totals[cohort, 'hits'] += uses
    for cohort, expected in [(726,(690,4,8,169)), (876,(45,1,2,114)), (1124,(35,1,1,16))]:
        if tuple(totals[cohort,k] for k in ('words','eligible','sources','hits')) != expected:
            raise ValueError(f'Changed counts in cohort ending at {cohort}')
    return found


def order(words):
    """Six rounds in three mirrored pairs. Randomise pair order and balance the two methods."""
    def shuffled(label):
        return sorted(words, key=lambda w: sha256(f'{SEED}/{label}/{w}'.encode()).digest())
    for trial in range(REPEATS):
        first = set(shuffled(f'first{trial//2}')[:len(words)//2])
        for j,w in enumerate(shuffled(f'order{trial}')):
            sequence = METHODS if (w in first) != bool(trial%2) else METHODS[::-1]
            for k,method in enumerate(sequence):
                yield trial+1, 2*j+k+1, w, method


def jobs():
    """Read back every checkpoint and compare theorem statements before timing."""
    found = screen()
    prepared = {}
    for w,(period,n,uses) in found.items():
        # The established generator includes spend on source certificates.
        pair = variants(w, CUTOFF)
        first = pair['regular'][1]
        other = pair['internal'][1]
        if (expand(first) != expand(other) or first.split('theorem replay')[-1] !=
                other.split('theorem replay')[-1]):
            raise ValueError('Different boundaries or goal for '+w)
        for name, key in zip(METHODS, ('regular','internal'), strict=True):
            meta, text = pair[key]
            if meta[6:8] != ((0,0) if name=='direct' else (n,uses)):
                raise ValueError('Incorrect selection for '+w)
            prepared[w,name] = (meta[2:],text)
    for trial,position,w,method in order(found):
        meta,text = prepared[w,method]
        yield (trial,position,w,found[w][0],method,*meta), text


def benchmark():
    os.environ['LEAN_NUM_THREADS'] = '2'
    run(HERE,'lake','build','TurmiteInterop.IntervalReplay',stdout=sys.stderr)
    def setting(key):
        return run(HERE,'lake','env','printenv',key,stdout=subprocess.PIPE).stdout.strip()
    lean_path, tools = setting('LEAN_PATH'), Path(setting('LEAN_SYSROOT'))/'bin'
    version = run(HERE, tools/'lean','--version', stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Require the pinned Lean release, got '+version)
    host = (platform.platform(), os.cpu_count(), version, platform.python_version(), 2)
    tasks = list(jobs())
    # Warm up imports and both methods on the prior pilot, outside measurements.
    pilot = 'LLLLLLLLLLLLRLRR'
    for method in METHODS:
        text = next(source for spec,source in tasks if (spec[2],spec[4]) == (pilot,method))
        print('Warm-up',method,flush=True,file=sys.stderr)
        measure(tools,lean_path,text)
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,text in tasks:
        print('Timing',*spec[:5],flush=True,file=sys.stderr)
        start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        before = os.getloadavg()[0]
        stats = measure(tools,lean_path,text)
        writer.writerow((*spec,*host,start,f'{before:.3f}',*stats,f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()


def validate(path):
    with path.open(newline='') as stream:
        reader = csv.DictReader(stream,strict=True)
        if reader.fieldnames != FIELDS:
            raise ValueError('Wrong timing columns')
        rows = list(reader)
    if len(rows) != 6*REPEATS*len(METHODS):
        raise ValueError('Unexpected number of runs')
    host, last, sizes, records = None, None, {}, {}
    first = Counter()
    for row,(spec,_) in zip(rows,jobs(),strict=True):
        if None in row or any(not value for value in row.values()):
            raise ValueError('Missing or unexpected field')
        if tuple(row[k] for k in META) != tuple(map(str,spec)):
            raise ValueError('Mismatched order, source or counts for '+str(spec[:5]))
        env = tuple(row[k] for k in ENV)
        if (host is not None and host != env or int(row['cpu_count']) < 1 or
                row['lean_threads']!='2' or not row['lean_version'].startswith('Lean (version 4.37.1,')):
            raise ValueError('Inconsistent host settings')
        host = env
        started = datetime.fromisoformat(row['utc_start'])
        if started.tzinfo != timezone.utc or (last is not None and started <= last):
            raise ValueError('Unexpected UTC timestamp order')
        last = started
        trial, position, w, _, method = spec[:5]
        if position%2:
            first[w,method] += 1
            first[trial,method] += 1
        record = {}
        for key in ('source_bytes',*MEASURE,'load1_start','load1_end'):
            value = int(row[key]) if key.endswith('_bytes') else float(row[key])
            if not isfinite(value) or value < 0 or (not value and not key.startswith('load')):
                raise ValueError('Invalid '+key)
            record[key] = value
        if sizes.setdefault((w,method),record['olean_bytes']) != record['olean_bytes']:
            raise ValueError('Compiled size changed within a method for '+w)
        records[trial,w,method] = record
    if (len(records) != len(rows) or len(first) != 24 or set(first.values()) != {3}):
        raise ValueError('Unbalanced order or missing pair')
    return records


def report(records):
    words = sorted({w for _,w,_ in records})
    loads = [r[k] for r in records.values() for k in ('load1_start','load1_end')]
    print(f'One-minute load, min / median / max: {min(loads):.3f} / {median(loads):.3f} / {max(loads):.3f}')
    for key in ('check_s','replay_s'):
        print(key,'word, direct median, restricted median, paired median ratio, restricted faster')
        for w in words:
            pairs = [[records[i,w,m][key] for m in METHODS] for i in range(1,REPEATS+1)]
            print(w, *(f'{median(col):.3f}' for col in zip(*pairs)),
                  f'{median(b/a for a,b in pairs):.4f}',sum(b<a for a,b in pairs))
        for t in range(1,REPEATS+1):
            print('Round',t,*(f'{sum(records[t,w,m][key] for w in words):.3f}' for m in METHODS))
        for group in (None, *METHODS):
            pairs = [(records[t,w,'direct'][key], records[t,w,'restricted'][key])
                     for t,p,w,m in order(words) if p%2 and group in (None,m)]
            print('First',group or 'either', 'pairs',len(pairs),'median ratio',
                  f'{median(b/a for a,b in pairs):.4f}', 'restricted faster', sum(b<a for a,b in pairs))
    for key in ('source_bytes','olean_bytes'):
        print(key, *(sum(records[1,w,m][key] for w in words) for m in METHODS))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--input',type=Path,default=HERE/'frequent-benchmark.csv')
    options.add_argument('--run',action='store_true')
    args = parser.parse_args()
    if args.run:
        if sys.platform not in ('darwin','linux'):
            parser.error('Peak RSS accounting requires macOS or Linux')
        benchmark()
    else:
        report(validate(args.input))
