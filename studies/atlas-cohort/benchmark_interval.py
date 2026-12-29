"""Time 31 fixed intervals and a split variant on six hit-count ranks.

The three methods prove the same Segment from move 256 to 8192. They
share the frame, word, imports and all 256-step snapshots. Each module
runs in a fresh process. Compiler time includes kernel checking. A
second process checks just the new module's declarations against the
already built imports. The two passes visit the jobs in reverse order.

On macOS or Linux with Python 3.10 or newer and Lean installed
    python3 -B benchmark_interval.py --run > /tmp/interval.csv
    python3 -B benchmark_interval.py --input /tmp/interval.csv
Add --frequent to test the highest-hit rule using only sources with
at least 16 translated uses, alongside direct and full internal replay.
By default, regenerate the sources and validate the stored measurements.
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
from generate_876 import BITS, BOX, HERE, STEP, STOP, selected, share, snapshot, walk
from generate_interval import WIDTH, events, parts, sources
from generate_segments import tree

METHODS = ('regular', 'internal', 'split')
INDICES = (0, 9, 18, 26, 35, 44)
FIELDS = ('trial order rank rule method start end moves intervals sources translations '
          'source_sha256 source_bytes olean_bytes check_s check_rss_bytes '
          'replay_s replay_rss_bytes').split()
BOUNDARIES = tuple(range(STEP, STOP+1, STEP))


def module(word, method, local, intervals, states):
    """Each interval record supplies its start, end and list of Lean actions."""
    turns = ','.join('.left' if c == 'L' else '.right' for c in word)
    lines = ['import TurmiteInterop.IntervalReplay',
             'namespace Control', 'open TurmiteInterop TurmiteInterop.SparseReplay',
             'set_option autoImplicit false', 'set_option maxRecDepth 65536',
             'set_option maxHeartbeats 64000000', 'set_option Elab.async false',
             f'def rule : Word := ⟨[{turns}],by decide⟩',
             f'def grid : Replay.Frame := ⟨{",".join(map(str, BOX))},{BITS}⟩']
    if method != 'regular':
        lines.extend(local)
    times = [STEP, *(b for _, b, _ in intervals)]
    if [a for a, _, _ in intervals] != times[:-1] or times[-1] != STOP:
        raise ValueError('Segments must be consecutive and span the target')
    lines.extend(share({t: states[t] for t in times}))
    names = []
    for a, b, actions in intervals:
        if not a < b:
            raise ValueError('Empty interval')
        name = f'part{b}'
        lines.append(f'theorem {name} : Segment grid rule at{a} at{b} {b-a} :=')
        if method == 'regular':
            lines.append('  MovingReplay.certify (by decide +kernel)')
        else:
            code = ','.join(actions)
            lines.append(f'  IntervalReplay.certify (parts := [{code}]) (by decide +kernel)')
        names.append(name)
    join = tree(names).replace('Frame.Segment.append', 'Segment.append')
    lines += [f'theorem replay : Segment grid rule at{STEP} at{STOP} {STOP-STEP} :=',
              '  '+join, 'end Control', '']
    return '\n'.join(lines)


def expand(text):
    """Read back emitted snapshots, resolving any shared tile literals."""
    refs = dict(re.findall(r'^def (piece\d+) : Nat := (0x[0-9a-f]+)$', text, re.M))
    data = re.findall(r'^def at(\d+) : Snapshot := (.+)$', text, re.M)
    return [(int(t), re.sub(r'piece\d+', lambda m: refs[m[0]], s)) for t, s in data]


def variants(word, minimum=1):
    steps, seeds, targets = events(word)
    if minimum > 1:
        counts = Counter(u for u, *_ in targets.values())
        seeds = {u: cells for u, cells in seeds.items() if counts[u] >= minimum}
        targets = {t: hit for t, hit in targets.items() if hit[0] in seeds}
    # Use a literal rule in all three modules to avoid importing Atlas proofs.
    local = [line.replace('(ant band)', 'rule') for line in sources(word, steps, seeds)]
    compact, split = [], []
    for a in BOUNDARIES[:-1]:
        block = parts(a, seeds, targets)
        if not block or block[0][0] != a or block[-1][1] != a+STEP:
            raise ValueError('Changed interval boundaries for '+word)
        compact.append((a, a+STEP, [x for _, _, x in block]))
        split.extend((u, v, [x]) for u, v, x in block)
    _, saved = walk(word, STOP, 1, WIDTH)
    times = [STEP, *(b for _, b, _ in split)]
    states = {t: snapshot(BOX, BITS, *saved[t], True) for t in times}
    common = [(t, states[t]) for t in BOUNDARIES]
    actions = ','.join(x for _, _, (x,) in split)
    result = {}
    for method in METHODS:
        intervals = split if method == 'split' else compact
        text = module(word, method, local, intervals, states)
        expected = list(states.items()) if method == 'split' else common
        if expand(text) != expected:
            raise ValueError('Changed snapshot in '+method+' '+word)
        plans = re.findall(r'^  IntervalReplay\.certify \(parts := \[(.*)\]\)', text, re.M)
        if ','.join(plans) != ('' if method == 'regular' else actions):
            raise ValueError('Changed local actions in '+method+' '+word)
        src = len(seeds) if method != 'regular' else 0
        hits = len(targets) if method != 'regular' else 0
        if (text.count('theorem part') != len(intervals) or text.count('theorem src') != src or
                text.count('.turnHit ') != hits or text.count('.turnSeed ') != src):
            raise ValueError('Wrong intervals, sources or translations for '+word)
        raw = text.encode()
        result[method] = ((word, method, STEP, STOP, STOP-STEP, len(intervals), src, hits,
                           sha256(raw).hexdigest(), len(raw)), text)
    return result


def coverage():
    """Describe frequency cutoffs without timing or changing the original study."""
    print('Minimum uses, rules, sources, hits, moves, sites, changed blocks, fully changed')
    blocks = [(r['rule'], *hit) for r in selected() for hit in events(r['rule'])[2].values()]
    frequency = Counter((w,u) for w,u,*_ in blocks)
    for k in (1,2,3,4,6,8,10,16):
        kept = [(w,len(cells),d) for w,u,_,cells,d in blocks if frequency[w,u] >= k]
        print(k,len({w for w,_,_ in kept}),sum(n >= k for n in frequency.values()),
              len(kept),WIDTH*len(kept),sum(n for _,n,_ in kept),
              sum(d > 0 for _,_,d in kept),sum(d == WIDTH for _,_,d in kept),sep=', ')


def jobs(frequent=False):
    """Sort by increasing number of translated uses, then lexicographic word."""
    words = [r['rule'] for r in selected()]
    if len(set(words)) != 45 or len(words) != 45 or (STEP, STOP, WIDTH) != (256, 8192, 16):
        raise ValueError('Unexpected cohort or boundaries')
    ranked = sorted((len(events(w)[2]), w) for w in words)
    tasks = []
    for i, index in enumerate(INDICES[-1:] if frequent else INDICES):
        _, word = ranked[index]
        by_method = variants(word)
        methods = METHODS
        if frequent:
            limited = variants(word, 16)
            meta, text = limited['internal']
            if limited['regular'] != by_method['regular'] or meta[6:8] != (2,114):
                raise ValueError('Changed limited reuse experiment')
            by_method['frequent'] = ((word,'frequent',*meta[2:]),text)
            methods = ('regular','frequent','internal')
        shift = i % len(methods)
        for method in methods[shift:]+methods[:shift]:
            meta, text = by_method[method]
            tasks.append(((index+1, *meta), text))
    for trial, rows in enumerate((tasks, reversed(tasks)), 1):
        for position, (meta, text) in enumerate(rows, 1):
            yield (trial, position, *meta), text


def benchmark(frequent=False):
    os.environ['LEAN_NUM_THREADS'] = '2'
    run(HERE, 'lake', 'build', 'TurmiteInterop.IntervalReplay', stdout=sys.stderr)

    def setting(key):
        return run(HERE, 'lake', 'env', 'printenv', key, stdout=subprocess.PIPE).stdout.strip()

    lean_path, toolchain = setting('LEAN_PATH'), Path(setting('LEAN_SYSROOT'))/'bin'
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(FIELDS)
    for spec, text in jobs(frequent):
        print('Timing', *spec[:5], file=sys.stderr, flush=True)
        writer.writerow((*spec, *measure(toolchain, lean_path, text)))
        sys.stdout.flush()


def validate(path, frequent=False):
    """Regenerate each timed module and check both passes in schedule order."""
    with path.open(newline='') as stream:
        reader = csv.DictReader(stream, strict=True)
        if reader.fieldnames != FIELDS:
            raise ValueError('Changed timing columns')
        rows = list(reader)
    if len(rows) != 2*len(METHODS)*(1 if frequent else len(INDICES)):
        raise ValueError('Expected two complete rounds of all selected rules and methods')
    records = {}
    for row, (spec, _) in zip(rows, jobs(frequent), strict=True):
        if None in row or None in row.values():
            raise ValueError('Missing or unexpected CSV field')
        if tuple(row[k] for k in FIELDS[:len(spec)]) != tuple(map(str, spec)):
            raise ValueError('Timing metadata or source differs for '+str(spec[:5]))
        item = Counter()
        for key in ('moves', 'intervals', 'sources', 'translations', 'source_bytes',
                    'olean_bytes', 'check_s', 'check_rss_bytes', 'replay_s', 'replay_rss_bytes'):
            value = float(row[key]) if key.endswith('_s') else int(row[key])
            if (not isfinite(value) or value < 0 or
                    (value == 0 and key not in ('sources', 'translations'))):
                raise ValueError('Invalid measurement for '+key)
            item[key] = value
        trial, _, rank, _, method = spec[:5]
        if trial == 2 and item['olean_bytes'] != records[1, rank, method]['olean_bytes']:
            raise ValueError('Compiled size changed between repetitions')
        records[trial, rank, method] = item
    return records


def report(records, frequent=False):
    """Show individual pairs and separate wall-time totals for each pass."""
    ranks = [i+1 for i in INDICES]
    if frequent:
        ranks = ranks[-1:]
    print('| Trial | Rank | Method | Moves | Intervals | Sources | Uses | Source B | '
          'Compiled B | Compile s | Replay s | Both passes s |')
    print('| ---: | ---: | --- |' + ' ---: |'*9)
    for trial in (1, 2):
        for rank in (ranks if frequent else (*ranks, 'All')):
            for method in (('regular','frequent','internal') if frequent else METHODS):
                if rank == 'All':
                    r = sum((records[trial, i, method] for i in ranks), Counter())
                else:
                    r = records[trial, rank, method]
                integers = ' | '.join(f'{r[k]:,}' for k in (
                    'moves', 'intervals', 'sources', 'translations', 'source_bytes', 'olean_bytes'))
                print(f"| {trial} | {rank} | {method} | {integers} | {r['check_s']:.3f} | "
                      f"{r['replay_s']:.3f} | {r['check_s']+r['replay_s']:.3f} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frequent', action='store_true', help='test only heavily used local sources on rank 45')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--run', action='store_true', help='time both rounds and emit raw CSV')
    options.add_argument('--input', type=Path,
                         help='validate and summarize a CSV file')
    args = parser.parse_args()
    if args.run:
        if sys.platform not in ('darwin', 'linux'):
            parser.error('Peak RSS accounting requires macOS or Linux')
        benchmark(args.frequent)
    else:
        if args.frequent:
            coverage()
        default = 'interval-frequent.csv' if args.frequent else 'interval-benchmark.csv'
        report(validate(args.input or HERE/default, args.frequent), args.frequent)


if __name__ == '__main__':
    main()
