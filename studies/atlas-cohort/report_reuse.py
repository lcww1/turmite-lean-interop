"""Check timed sources and reproduce the full and split certificate tables."""
import argparse
from collections import defaultdict
from pathlib import Path
import csv
from math import isfinite
from statistics import median

from benchmark_reuse import END, FIELDS, HALF, HERE, METHODS, STEP, checkpoints, inputs, order

TRIALS = 3


def declarations(text):
    """Collect each data declaration and segment proof in source order."""
    body = []
    for line in text.splitlines():
        if line.startswith(('theorem replay ', 'theorem prefixReplay ')):
            break
        if line and (body or line.startswith(('def at', 'def patch', 'def tile'))):
            body.append(line)
    return body


def check_source(text, method, stage, literal):
    """Check the timed proof boundary and recount the supplied data expressions."""
    if stage == 'baseline':
        return
    count = (END if stage == 'full' else HALF) // STEP
    anchors = count if method == 'shared' else count // int(method)
    if (text.count('MovingReplay.certify (by decide +kernel)') != anchors or
            text.count('PatchReplay.certify (by decide +kernel)') != count-anchors):
        raise ValueError('Unexpected proof count')
    end = HALF if stage == 'prefix' else END
    theorem = 'prefixReplay' if stage == 'prefix' else 'replay'
    if f'theorem {theorem} : Segment grid rule initial at{end} {end} :=' not in text:
        raise ValueError('Different final theorem')
    if stage == 'warm' and not (text.startswith('import Prefix\n') and
                                '(Segment.append prefixReplay ' in text):
        raise ValueError('Warm proof does not compose the imported prefix')
    data = [line.split(' := ', 1)[1] for line in declarations(text) if line.startswith('def ')]
    if sum(len(rhs.encode()) for rhs in data if not rhs.startswith('PatchReplay.apply ')) != literal:
        raise ValueError('Literal byte count differs from data declarations')


def collect(path):
    saved = checkpoints()
    with path.open() as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != FIELDS:
            raise ValueError('Unexpected CSV header')
        rows = list(reader)
    expected = [(trial, method, stage) for trial in range(1, TRIALS+1)
                for method, stage in order(trial)]
    if len(rows) != len(expected):
        raise ValueError('Missing or repeated measurements')
    groups, bodies = defaultdict(list), {}
    for r, (trial, method, stage) in zip(rows, expected):
        spec, raw = inputs(saved, trial, method, stage)
        if None in r or tuple(r[k] for k in FIELDS[:len(spec)]) != tuple(map(str, spec)):
            raise ValueError(f'Unexpected trial order, metadata, source digest or size at {trial} {method} {stage}')
        if any(not isfinite(float(r[k])) or float(r[k]) <= 0 for k in FIELDS[len(spec):]):
            raise ValueError('Measurements must be finite and positive')
        groups[method,stage].append(r)
        if trial == 1:
            text = raw.decode()
            check_source(text, method, stage, int(r['literal_bytes']))
            bodies[method,stage] = declarations(text)
    for key, rs in groups.items():
        if len({r['olean_bytes'] for r in rs}) != 1:
            raise ValueError('Inconsistent compiled size for '+str(key))
    for method in ('1', '4'):
        if bodies[method,'full'] != bodies[method,'prefix'] + bodies[method,'warm']:
            raise ValueError('Split changed the checkpoint declarations or proof steps')
    return groups


def seconds(rows, field):
    values = [float(r[field]) for r in rows]
    return f'{median(values):.2f} ({min(values):.2f}–{max(values):.2f})'


def table(groups, keys):
    print('| Spacing or method | Stage | Literal B | Source B | Compiled B | Compile s | Replay s | Peak MiB |')
    print('| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |')
    for key in keys:
        rows = groups[key]
        sizes = [int(rows[0][k]) for k in ('literal_bytes','source_bytes','olean_bytes')]
        rss = [median(int(r[k]) for r in rows)/2**20 for k in ('check_rss_bytes','replay_rss_bytes')]
        print(f'| {key[0]} | {key[1]} | {sizes[0]:,} | {sizes[1]:,} | {sizes[2]:,} | '
              f"{seconds(rows,'check_s')} | {seconds(rows,'replay_s')} | {rss[0]:.1f} / {rss[1]:.1f} |")
    print()


def paired(groups):
    """Sum within each trial before taking medians. Each prefix is counted once."""
    print('| Spacing | Split source B | Split compiled B | Prefix + warm compile s | Prefix + warm replay s |')
    print('| ---: | ---: | ---: | ---: | ---: |')
    for method in ('1', '4'):
        totals = [{k: float(a[k])+float(b[k]) for k in ('check_s','replay_s')}
                  for a,b in zip(groups[method,'prefix'], groups[method,'warm'])]
        sizes = [sum(int(groups[method,s][0][k]) for s in ('prefix', 'warm'))
                 for k in ('source_bytes', 'olean_bytes')]
        print(f"| {method} | {sizes[0]:,} | {sizes[1]:,} | "
              f"{seconds(totals,'check_s')} | {seconds(totals,'replay_s')} |")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('csv', type=Path, nargs='?', default=HERE/'reuse-benchmark.csv')
    groups = collect(parser.parse_args().csv)
    table(groups, [('baseline','baseline'), *((m,'full') for m in METHODS)])
    table(groups, [(m,s) for m in ('1','4') for s in ('prefix','warm')])
    paired(groups)
