"""Measure three checkpoint spacings in the final complete block of Mega16.

With no options, regenerate the candidate texts and audit the two recorded sessions.
Use --run to compile and replay the benchmarks in fresh processes.
"""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from hashlib import sha256
from itertools import permutations
from math import isfinite
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys

from benchmark_frequent import ENV, MEASURE
from benchmark_sparse import measure, run
from generate_quad import HERE, WORD, append

START, STOP = 16_760_832, 16_777_216
MOVES = STOP - START
SPACINGS = (512, 1024, 2048)
SHARED = HERE / 'Mega16/Shared.lean'
BLOCK = HERE / f'Mega16/Block{STOP}.lean'
META = ('round order rule start end moves spacing intervals local_states local_tiles '
        'shared_sha256 block_sha256 source_sha256 source_bytes').split()
FIELDS = META + ENV + ['utc_start', 'load1_start'] + MEASURE + ['load1_end']


def digest(data):
    return sha256(data).hexdigest()


def module(block, step):
    """Thin the verified block, pruning unused names and inlining single-use local tiles."""
    if step not in SPACINGS or WORD != 'LLRRRRLRRLRLRLRR':
        raise ValueError('Unexpected spacing or rule')
    values = re.findall(r'^def (tile\d+At\d+) : Nat := (0x[0-9a-f]+)$', block, re.M)
    saved = re.findall(r'^def at(\d+) : Snapshot := (.+)$', block, re.M)
    if (len(values) != len(dict(values)) or len(values) != 44 or
            [int(t) for t,_ in saved] != list(range(START+512, STOP, 512))):
        raise ValueError('Unexpected 512-step block')
    states = {int(t):s for t,s in saved if int(t) % step == 0}
    tile = r'tile\d+At\d+'
    counts = Counter(re.findall(tile, '\n'.join(states.values())))
    named = {k:v for k,v in values if counts[k] > 1}
    inline = {k:v for k,v in values if counts[k] == 1}
    local = dict(values)
    lines = ['import Mega16.Shared', 'namespace Control',
             'open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay',
             f'open TurmiteLean.Highways.Frontier.{WORD} (band)',
             f'open AtlasFrontier.Mega16.{WORD}',
             'set_option autoImplicit false', 'set_option maxRecDepth 65536',
             'set_option maxHeartbeats 32000000', 'set_option Elab.async false']
    lines += [f'def {k} : Nat := {v}' for k,v in named.items()]
    parts = []
    times = range(START, STOP+1, step)
    for end in times[1:]:
        if end < STOP:
            state = re.sub(tile, lambda m:inline.get(m[0], m[0]), states[end])
            if (re.sub(tile, lambda m:named.get(m[0], m[0]), state) !=
                    re.sub(tile, lambda m:local.get(m[0], m[0]), states[end])):
                raise ValueError('Changed checkpoint')
            lines.append(f'def at{end} : Snapshot := {state}')
        parts.append(f'part{end}')
        lines += [f'theorem part{end} : Segment grid (ant band) at{end-step} at{end} {step} :=',
                  '  MovingReplay.certify (by decide +kernel)', '']
    lines += ['attribute [local irreducible] ' + ' '.join(f'at{t}' for t in times),
              f'theorem replay : Segment grid (ant band) at{START} at{STOP} {MOVES} :=',
              '  ' + append(parts), 'end Control', '']
    return '\n'.join(lines), len(named)


def schedule(reverse=False):
    """All six permutations. Each ordered pair occurs twice within rounds."""
    rows = sorted(permutations(SPACINGS), key=lambda row:digest(f'long-spacing-v1/{row}'.encode()))
    if reverse:
        rows = [row[::-1] for row in rows[::-1]]
    pairs = Counter((a,b) for row in rows for a,b in zip(row, row[1:]))
    if (any(Counter(column) != Counter(SPACINGS*2) for column in zip(*rows)) or
            pairs != Counter(list(permutations(SPACINGS, 2))*2)):
        raise ValueError('Unbalanced order')
    return rows


def jobs(reverse=False):
    block = BLOCK.read_bytes()
    hashes = digest(SHARED.read_bytes()), digest(block)
    texts = {step:module(block.decode(), step) for step in SPACINGS}
    for trial,row in enumerate(schedule(reverse), 1):
        for pos,step in enumerate(row, 1):
            text,aliases = texts[step]
            data = text.encode()
            yield (trial, pos, WORD, START, STOP, MOVES, step, MOVES//step, MOVES//step-1,
                   aliases, *hashes, digest(data), len(data)), text


def tools_for(target):
    os.environ['LEAN_NUM_THREADS'] = '2'
    run(HERE, 'lake', 'build', target, stdout=sys.stderr)
    def setting(name):
        return run(HERE, 'lake', 'env', 'printenv', name, stdout=subprocess.PIPE).stdout.strip()
    path, tools = setting('LEAN_PATH'), Path(setting('LEAN_SYSROOT'))/'bin'
    version = run(HERE, tools/'lean', '--version', stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Use pinned Lean')
    return tools, path, version


def benchmark(reverse):
    if sys.platform not in ('darwin', 'linux'):
        raise ValueError('Peak RSS measurement needs macOS or Linux')
    tools, path, version = tools_for('Mega16.Shared')
    host = (platform.platform(), os.cpu_count(), version, platform.python_version(), 2)
    work = list(jobs(reverse))
    for step in (2048, 512):
        print('Warm-up', step, file=sys.stderr, flush=True)
        measure(tools, path, next(text for spec,text in work if spec[6] == step))
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,text in work:
        print('Timing', spec[0], spec[1], spec[6], file=sys.stderr, flush=True)
        start = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        before = os.getloadavg()[0]
        metrics = measure(tools, path, text)
        writer.writerow((*spec, *host, start, f'{before:.3f}', *metrics, f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()


def validate(file, reverse=False):
    with file.open(newline='') as src:
        reader = csv.DictReader(src, strict=True)
        if reader.fieldnames != FIELDS:
            raise ValueError('Changed columns')
        rows = list(reader)
    if len(rows) != len(schedule())*len(SPACINGS):
        raise ValueError('Incomplete trial set')
    sizes, values = {}, {}
    host, previous, elapsed = None, None, None
    for row,(spec,_) in zip(rows, jobs(reverse), strict=True):
        if None in row or not all(row.values()) or tuple(row[k] for k in META) != tuple(map(str, spec)):
            raise ValueError('Changed schedule, benchmark inputs or generated source')
        machine = tuple(row[k] for k in ENV)
        start = datetime.fromisoformat(row['utc_start'])
        if (host and host != machine or start.tzinfo != timezone.utc or
                row['lean_threads'] != '2' or not row['lean_version'].startswith('Lean (version 4.37.1,')
                or int(row['cpu_count']) < 1):
            raise ValueError('Unexpected host or toolchain')
        # The elapsed values and the UTC readings have millisecond precision.
        if previous and (start <= previous or (start-previous).total_seconds() + .002 < elapsed):
            raise ValueError('Overlapping trials')
        host, previous = machine, start
        trial, step = spec[0], spec[6]
        values[trial, step] = item = dict(host=host, start=start)
        for k in ('source_bytes', *MEASURE, 'load1_start', 'load1_end'):
            n = int(row[k]) if k.endswith('_bytes') else float(row[k])
            if not isfinite(n) or n < 0 or (not n and not k.startswith('load')):
                raise ValueError('Invalid measurement ' + k)
            item[k] = n
        elapsed = item['serial_s'] = item['check_s'] + item['replay_s']
        if sizes.setdefault(step, item['olean_bytes']) != item['olean_bytes']:
            raise ValueError('Changed compiled size across identical sources')
    return values


def combined(first, second):
    """Keep the sessions paired by round. Do not form pairs across sessions."""
    end = next(reversed(first.values()))
    start = next(iter(second.values()))
    if (end['host'] != start['host'] or
            (start['start']-end['start']).total_seconds()+.002 < end['check_s']+end['replay_s']):
        raise ValueError('Changed host or overlapping sessions')
    for step in SPACINGS:
        if first[1,step]['olean_bytes'] != second[1,step]['olean_bytes']:
            raise ValueError('Changed compiled size between sessions')
    offset = len(schedule())
    return first | {(i+offset, step):v for (i,step),v in second.items()}


def report(values):
    loads = [r[k] for r in values.values() for k in ('load1_start', 'load1_end')]
    print(f'Load min, median, max {min(loads):.3f} {median(loads):.3f} {max(loads):.3f}')
    trials = range(1, len(values)//len(SPACINGS)+1)
    mib = 2**20
    print('Spacing | source B | olean B | compile s | replay s | compile MiB | replay MiB')
    metrics = ('source_bytes', 'olean_bytes', 'check_s', 'replay_s', 'check_rss_bytes', 'replay_rss_bytes')
    for step in SPACINGS:
        a,b,c,d,e,f = [median(values[i,step][key] for i in trials) for key in metrics]
        print(f'{step} | {a:,.0f} | {b:,.0f} | {c:.4f} | {d:.4f} | {e/mib:.1f} | {f/mib:.1f}')
    # Report each worker’s measured peak separately from per-million rates.
    print('Spacing | source MiB/M | olean MiB/M | compile s/M | replay s/M | max compile MiB | max replay MiB')
    for step in SPACINGS:
        a,b,c,d = [median(values[i,step][key] for i in trials)*1e6/MOVES for key in metrics[:4]]
        e,f = [max(values[i,step][key] for i in trials)/mib for key in metrics[4:]]
        print(f'{step} | {a/mib:.2f} | {b/mib:.2f} | {c:.1f} | {d:.1f} | {e:.1f} | {f:.1f}')
    print('Paired % changes from 512, median [range], lower in n rounds')
    for step in SPACINGS[1:]:
        for key in (*metrics, 'serial_s'):
            r = [100*(values[i,step][key]/values[i,512][key]-1) for i in trials]
            print(step, key, f'{median(r):+.2f} [{min(r):+.2f}, {max(r):+.2f}]',
                  f'{sum(x<0 for x in r)}/{len(r)}')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--input', type=Path, help='audit one new session')
    group.add_argument('--run', action='store_true')
    cli.add_argument('--reverse', action='store_true', help='use the reversed schedule with --input or --run')
    args = cli.parse_args()
    if args.run:
        benchmark(args.reverse)
    elif args.input:
        report(validate(args.input, args.reverse))
    elif args.reverse:
        cli.error('--reverse requires --run or --input')
    else:
        first = validate(HERE/'long-spacing.csv')
        second = validate(HERE/'long-spacing-reverse.csv', True)
        both = combined(first, second)
        print('First session', *schedule())
        report(first)
        print('Second session', *schedule(True))
        report(second)
        print('Both sessions')
        report(both)
