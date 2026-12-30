"""Replay the same nine Mega24 blocks at two spacings across the last expansion.

With no arguments, audit the recorded measurements against the checked-in
inputs. With --run, compile and replay both generated proof families and
write the measurements to stdout. See EXIT-SPACING.md for the protocol.
"""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from math import isfinite
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from benchmark_long_spacing import HERE, WORD, append, digest, tools_for
from benchmark_frequent import ENV

START, EXIT, STOP = 24_477_696, 24_534_847, 24_608_768
BOUNDS = sorted([*range(START, STOP+1, 16_384), EXIT])
BLOCKS = list(zip(BOUNDS, BOUNDS[1:]))
WORKERS = len(BLOCKS)
SPACINGS = (512, 1024)
ORDER = (SPACINGS, SPACINGS[::-1], SPACINGS[::-1], SPACINGS)
JOIN = 'ExitJoin'
NAMES = [f'ExitBlock{end}' for _,end in BLOCKS]
OPTIONS = ['namespace ExitTrial', 'open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay',
           f'open TurmiteLean.Highways.Frontier.{WORD} (band)',
           f'open AtlasFrontier.Mega24.{WORD}',
           'set_option autoImplicit false', 'set_option maxRecDepth 65536',
           'set_option maxHeartbeats 32000000', 'set_option Elab.async false']
META = ('round order rule start exit stop spacing intervals internal_states local_tiles '
        'input_sha256 sources_sha256 source_bytes workers').split()
MEASURES = ('compile_s compile_cpu_s compile_max_bytes compile_sum_bytes '
            'transfer_s transfer_bytes replay_s replay_cpu_s replay_bytes replay_transfer_s '
            'replay_transfer_bytes olean_bytes').split()
FIELDS = META + ENV + ['utc_start', 'load1_start'] + MEASURES + ['load1_end']


def interior(lo, hi, step):
    """Always split at EXIT. Resume the original global lattice afterwards."""
    return range((lo//step+1)*step, hi, step)


def block(lo, hi, step, source):
    states = re.findall(r'^def at(\d+) : Snapshot := (.+)$', source, re.M)
    tiles = re.findall(r'^def (tile\d+At\d+) : Nat := (0x[0-9a-f]+)$', source, re.M)
    if (step not in SPACINGS or [int(t) for t,_ in states] != list(interior(lo, hi, 512))
            or len(dict(tiles)) != len(tiles)):
        raise ValueError('Unexpected checkpoint layout')
    first = f'after{lo}' if lo == EXIT else f'at{lo}'
    grid = 'grid5' if hi <= EXIT else 'grid'
    goal = f'theorem block{hi} : Segment {grid} (ant band) {first} at{hi} {hi-lo} :='
    if source.count(goal) != 1:
        raise ValueError('Changed source obligation')
    saved = {int(t):s for t,s in states if int(t) % step == 0}
    token = r'tile\d+At\d+'
    count = Counter(re.findall(token, '\n'.join(saved.values())))
    named = {k:v for k,v in tiles if count[k] > 1}
    inline = {k:v for k,v in tiles if count[k] == 1}
    lines = ['import Mega24.Shared', *OPTIONS]
    lines += [f'def {k} : Nat := {v}' for k,v in named.items()]
    parts, names, prev = [], [first], lo
    for t in [*interior(lo, hi, step), hi]:
        if t < hi:
            literal = re.sub(token, lambda m:inline.get(m[0], m[0]), saved[t])
            lines.append(f'def at{t} : Snapshot := {literal}')
        if not 0 < t-prev <= step:
            raise ValueError('Invalid spacing')
        parts.append(f'part{t}')
        lines += [f'theorem part{t} : Segment {grid} (ant band) {names[-1]} at{t} {t-prev} :=',
                  '  MovingReplay.certify (by decide +kernel)']
        prev = t
        names.append(f'at{t}')
    lines += ['attribute [local irreducible] ' + ' '.join(names), goal,
              '  ' + append(parts), 'end ExitTrial', '']
    return '\n'.join(lines), len(saved), len(named)


def join():
    """Prove the actual transfer and compose the measured proofs in a separate module."""
    before = append([f'block{t}' for t in BOUNDS[1:] if t <= EXIT])
    after = append([f'block{t}' for t in BOUNDS[1:] if t > EXIT])
    return '\n'.join([*(f'import {name}' for name in NAMES), *OPTIONS,
        f'theorem transfer : pad5.check at{EXIT} after{EXIT} = true := by decide +kernel',
        f'theorem complete (opening : Segment grid5 (ant band) initial at{START} {START}) :',
        f'    Segment grid (ant band) initial at{STOP} {STOP} := by',
        f'  have early := opening.append {before}',
        f'  exact (Continue.Padding.lift_segment early transfer).append {after}',
        'end ExitTrial', ''])


def variants():
    if WORD != 'LLRRRRLRRLRLRLRR' or WORKERS != 9:
        raise ValueError('Unexpected control or partition')
    data = HERE/'Mega24'
    original = [(data/f'Block{hi}.lean').read_bytes() for _,hi in BLOCKS]
    inputs = digest((data/'Shared.lean').read_bytes() + b''.join(original))
    for step in SPACINGS:
        texts, states, tiles = {}, 0, 0
        for name,(lo,hi),source in zip(NAMES, BLOCKS, original, strict=True):
            texts[name], n, k = block(lo, hi, step, source.decode())
            states += n
            tiles += k
        texts[JOIN] = join()
        combined = ''.join(texts.values()).encode()
        yield (WORD, START, EXIT, STOP, step, states+WORKERS, states, tiles,
               inputs, digest(combined), len(combined), WORKERS), texts


def batch(folder, env, commands, replay=()):
    """Collect wall time and each direct child’s CPU usage and own peak RSS."""
    log = folder/'lean.log'
    peaks, cpu = [], 0.0
    with log.open('wb') as output:
        begun = time.monotonic()
        procs = []
        try:
            for args in commands:
                procs.append(subprocess.Popen(args, cwd=folder, env=env,
                                               stdout=output, stderr=subprocess.STDOUT))
            for proc in procs:
                _,status,usage = os.wait4(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
                peaks.append(usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024))
                cpu += usage.ru_utime + usage.ru_stime
            elapsed = time.monotonic() - begun
        finally:
            for proc in procs:
                proc.wait()
    lines = log.read_text().splitlines()
    if any(p.returncode for p in procs) or sorted(lines) != sorted('replaying '+m for m in replay):
        raise RuntimeError('Failed check or unexpected Lean output: ' + '\n'.join(lines)[:1800])
    return f'{elapsed:.3f}', f'{cpu:.3f}', max(peaks), sum(peaks)


def measure(tools, path, texts):
    with TemporaryDirectory(prefix='exit-spacing-') as tmp:
        folder = Path(tmp)
        for name,text in texts.items():
            (folder/f'{name}.lean').write_bytes(text.encode())
        env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+path, LEAN_SYSROOT=str(tools.parent))
        def compile_one(name):
            return [tools/'lean', '-o', f'{name}.olean', f'{name}.lean']
        check = batch(folder, env, list(map(compile_one, NAMES)))
        transfer = batch(folder, env, [compile_one(JOIN)])
        def replay(names):
            cmd = [tools/'leanchecker', '--verbose', *names]
            return batch(folder, dict(env, LEAN_NUM_THREADS=str(len(names))), [cmd], names)
        grouped, joined = replay(NAMES), replay([JOIN])
        size = sum((folder/f'{name}.olean').stat().st_size for name in texts)
        return (*check, transfer[0], transfer[2], *grouped[:3], joined[0], joined[2], size)


def schedule():
    pairs = {meta[4]:(meta, texts) for meta,texts in variants()}
    for trial,steps in enumerate(ORDER, 1):
        for index,step in enumerate(steps, 1):
            meta,texts = pairs[step]
            yield (trial, index, *meta), texts


def benchmark():
    if sys.platform not in ('darwin','linux'):
        raise ValueError('RSS measurements require macOS or Linux')
    tools,path,version = tools_for('Mega24.Shared')
    host = (platform.platform(), os.cpu_count(), version, platform.python_version(), 2)
    jobs = list(schedule())
    for spec,texts in jobs[:2][::-1]:
        print('Warm-up', spec[6], file=sys.stderr, flush=True)
        measure(tools, path, texts)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(FIELDS)
    for spec,texts in jobs:
        print('Timing', spec[0], spec[1], spec[6], file=sys.stderr, flush=True)
        stamp = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        load = os.getloadavg()[0]
        values = measure(tools, path, texts)
        writer.writerow((*spec, *host, stamp, f'{load:.3f}', *values, f'{os.getloadavg()[0]:.3f}'))
        sys.stdout.flush()


def validate(file):
    """Regenerate inputs before interpreting the measurement columns."""
    with file.open(newline='') as src:
        reader = csv.DictReader(src, strict=True)
        if reader.fieldnames != FIELDS:
            raise ValueError('Changed columns')
        rows = list(reader)
    jobs = list(schedule())
    if len(rows) != len(jobs):
        raise ValueError('Incomplete trial set')
    values, sizes = {}, {}
    previous, elapsed, machine = None, None, None
    for row,(spec,_) in zip(rows, jobs, strict=True):
        if (None in row or not all(row.values())
                or tuple(row[k] for k in META) != tuple(map(str, spec))):
            raise ValueError('Changed inputs, generated Lean or trial schedule')
        host = tuple(row[k] for k in ENV)
        start = datetime.fromisoformat(row['utc_start'])
        if (machine and host != machine or start.tzinfo != timezone.utc
                or row['lean_threads'] != '2' or int(row['cpu_count']) < 1
                or not row['lean_version'].startswith('Lean (version 4.37.1,')):
            raise ValueError('Unexpected host or toolchain')
        if previous and (start <= previous or (start-previous).total_seconds()+.003 < elapsed):
            raise ValueError('Overlapping trials')
        machine, previous = host, start
        trial, step = spec[0], spec[6]
        values[trial, step] = item = {}
        for k in ['source_bytes', 'load1_start', 'load1_end', *MEASURES]:
            n = int(row[k]) if k.endswith('_bytes') else float(row[k])
            if not isfinite(n) or n < 0 or (not n and not k.startswith('load')):
                raise ValueError('Invalid measurement ' + k)
            item[k] = n
        if not item['compile_max_bytes'] <= item['compile_sum_bytes'] <= WORKERS*item['compile_max_bytes']:
            raise ValueError('Inconsistent compiler peaks')
        if sizes.setdefault(step, item['olean_bytes']) != item['olean_bytes']:
            raise ValueError('Compiled sizes vary for identical inputs')
        item['check_total_s'] = item['compile_s'] + item['transfer_s']
        item['replay_total_s'] = item['replay_s'] + item['replay_transfer_s']
        elapsed = item['wall_s'] = item['check_total_s'] + item['replay_total_s']
    return values


def report(values):
    loads = [v[k] for v in values.values() for k in ('load1_start','load1_end')]
    print('One-minute load min/median/max', min(loads), median(loads), max(loads))
    print('Median and maximum per spacing. Percentage changes are paired within rounds.')
    for k in next(iter(values.values())):
        if k.startswith('load'):
            continue
        scale = 2**20 if k.endswith('_bytes') else 1
        a,b = [[values[r,step][k]/scale for r in range(1,len(ORDER)+1)] for step in SPACINGS]
        paired = [(y/x-1)*100 for x,y in zip(a,b)]
        print(f'{k.replace("_bytes","_MiB"):22} {median(a):9.3f} {max(a):9.3f}'
              f' {median(b):9.3f} {max(b):9.3f} {median(paired):+7.2f}%'
              f' [{min(paired):+.2f}, {max(paired):+.2f}]')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--run', action='store_true')
    modes.add_argument('--csv', type=Path, default=HERE/'exit-spacing.csv')
    args = parser.parse_args()
    if args.run:
        benchmark()
    else:
        report(validate(args.csv))
