"""Compare translated replay, ordinary replay at identical boundaries, and 256-step intervals.

The sample comprises groups 1, 4 and 7 in roster order, 18 words in all.
The methods rotate so each occupies every timing position once. Each module
starts at the move-256 snapshot and checks the next 3,840 moves per word.
All methods share tile definitions within each word and have identical
imports and endpoints. Timings include process startup. The second
process checks the module's declarations against already built imports.
The source generator and checks of the imported panel proofs are untimed.

Run from the study directory on macOS or Linux with the pinned toolchain.
    python3 -B benchmark_local.py --run > /tmp/check-local.csv
    python3 -B benchmark_local.py --input /tmp/check-local.csv
With no options this validates and summarizes the checked-in CSV.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from math import isfinite
import os
from pathlib import Path
import re
import subprocess
import sys

from benchmark_sparse import measure, run
from generate_726 import HERE, STEP, STOP, selected, tracks

METHODS = ('local', 'split', 'regular')
GROUPS = (1, 4, 7)
FIELDS = ('group order method rules start end moves intervals sources translations '
          'source_sha256 source_bytes olean_bytes check_s check_rss_bytes '
          'replay_s replay_rss_bytes').split()


def snapshots(source):
    """Expand local names, then compare complete ordered checkpoint expressions."""
    result = {}
    for piece in source.split('namespace Run')[1:]:
        word = piece.splitlines()[0]
        refs = dict(re.findall(r'def (piece[0-9]+) : Nat := (0x[0-9a-f]+)', piece))
        for t, lit in re.findall(r'def at([0-9]+) : Snapshot := (.*)', piece):
            key = (word, int(t))
            if key in result:
                raise ValueError('Repeated checkpoint')
            result[key] = re.sub(r'piece[0-9]+', lambda m: refs[m[0]], lit)
    return result


def jobs():
    rows = selected()
    if len(rows) != 55 or (STEP, STOP) != (256, 4096):
        raise ValueError('Changed cohort or boundaries')
    variants = {}
    for method in METHODS:
        for path, text in tracks(rows, use=method == 'local', controls=method == 'regular'):
            if path.stem.startswith('Moves'):
                if method == 'local' and text.encode() != path.read_bytes():
                    raise ValueError('Timed source differs from the study '+str(path))
                variants[int(path.stem[5:]), method] = text
    for index, g in enumerate(GROUPS):
        words = [r['rule'] for r in rows[6*(g-1):6*g]]
        local, split, regular = (snapshots(variants[g, m]) for m in METHODS)
        keys = [(w, t) for w in words for t in range(STEP, STOP + 1, STEP)]
        common = {key: v for key, v in local.items() if key[1] % STEP == 0}
        if (list(regular) != keys or local != split or list(local) != list(split)
                or common != regular or list(common) != keys):
            raise ValueError('Changed checkpoints in group '+str(g))
        for pos, method in enumerate(METHODS[index:] + METHODS[:index], 1):
            text = variants[g, method]
            raw = text.encode()
            intervals = text.count('theorem part')
            src = text.count('theorem src')
            hits = text.count('  .translated')
            expected = len(regular if method == 'regular' else local) - len(words)
            if (intervals != expected or bool(src) != (method == 'local')
                    or bool(hits) != (method == 'local')):
                raise ValueError('Unexpected numbers of segments or translations')
            yield (g, pos, method, len(words), STEP, STOP, len(words)*(STOP-STEP), intervals,
                   src, hits, sha256(raw).hexdigest(), len(raw)), text


def benchmark():
    os.environ['LEAN_NUM_THREADS'] = '2'
    run(HERE, 'lake', 'build', 'Frontier726.Roster', 'Frontier726.Trail', stdout=sys.stderr)

    def setting(key):
        return run(HERE, 'lake', 'env', 'printenv', key, stdout=subprocess.PIPE).stdout.strip()

    lean_path, toolchain = setting('LEAN_PATH'), Path(setting('LEAN_SYSROOT'))/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(FIELDS)
    for spec, text in jobs():
        print('Timing group', spec[0], spec[2], file=sys.stderr, flush=True)
        writer.writerow((*spec, *measure(toolchain, lean_path, text)))
        sys.stdout.flush()


def validate(path):
    """Regenerate the nine sources and check metadata, order and measurements."""
    with path.open() as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != FIELDS:
            raise ValueError('Changed timing columns')
        rows = list(reader)
    if len(rows) != len(METHODS)*len(GROUPS):
        raise ValueError('Expected three methods for each of three groups')
    records = {}
    for row, (spec, _) in zip(rows, jobs(), strict=True):
        if None in row or None in row.values():
            raise ValueError('Missing or unexpected CSV field')
        if tuple(row[k] for k in FIELDS[:len(spec)]) != tuple(map(str, spec)):
            raise ValueError('Timing metadata or source differs for '+str(spec[:3]))
        item = Counter()
        for key in ('rules','moves','intervals','sources','translations','source_bytes',
                    'olean_bytes','check_s','check_rss_bytes','replay_s','replay_rss_bytes'):
            value = float(row[key]) if key.endswith('_s') else int(row[key])
            if not isfinite(value) or value < 0 or (value == 0 and key not in ('sources', 'translations')):
                raise ValueError('Invalid measurement for '+key)
            item[key] = value
        records[spec[0], spec[2]] = item
    return records


def report(records):
    """Sum wall times once per method, retaining each individual pairing."""
    print('| Group | Method | Rules | Moves | Intervals | Sources | Uses | Source B | '
          'Compiled B | Compile s | Replay s | Combined s |')
    print('| --- | --- |' + ' ---: |'*10)
    for g in (*GROUPS, 'All'):
        for method in METHODS:
            if g == 'All':
                r = sum((records[i, method] for i in GROUPS), Counter())
            else:
                r = records[g, method]
            integers = ' | '.join(f'{r[k]:,}' for k in (
                'rules','moves','intervals','sources','translations','source_bytes','olean_bytes'))
            print(f"| {g} | {method} | {integers} | {r['check_s']:.3f} | "
                  f"{r['replay_s']:.3f} | {r['check_s']+r['replay_s']:.3f} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--run', action='store_true', help='time the nine modules and emit raw CSV')
    options.add_argument('--input', type=Path, default=HERE/'local-benchmark.csv',
                         help='validate and summarize a CSV file')
    args = parser.parse_args()
    if args.run:
        if sys.platform not in ('darwin', 'linux'):
            parser.error('Peak RSS accounting requires macOS or Linux')
        benchmark()
    else:
        report(validate(args.input))


if __name__ == '__main__':
    main()
