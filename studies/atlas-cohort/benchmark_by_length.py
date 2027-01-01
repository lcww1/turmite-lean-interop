"""Audit the saved measurements, or collect new ones with --run OUTPUT.

Each trial is a fresh Lean process with the replay inputs already built.
Only the two synchronous proof commands lie between timing markers.
"""
import argparse
from collections import defaultdict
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

HERE = Path(__file__).resolve().parent
DEFAULT = HERE / 'by-length-timings.csv'
MODES = ('Original', 'Cheaper', 'Length')
PERIODS = (22280, 780)
COLUMNS = ('round order period method source_sha256 platform machine lean utc_start load1 '
           'probes_ns criterion_ns total_ns probes_ticks criterion_ticks').split()
MARK = 'run_cmd do IO.println s!"MARK {← IO.monoNanosNow} {← IO.getNumHeartbeats}"\n'


def design():
    """Every ordering once per period, alternating the first walk."""
    for i, methods in enumerate(permutations(MODES), start=1):
        for j, p in enumerate(PERIODS if i % 2 else reversed(PERIODS)):
            for k, mode in enumerate(methods, start=1):
                yield i, 3*j+k, p, mode


def instrument(period, mode):
    src = (HERE / 'ByLength' / f'{mode}{period}.lean').read_text()
    if 'set_option Elab.async false' not in src:
        raise ValueError('The intervals require synchronous elaboration')
    text = 'import Lean.Elab.Command\n' + src
    for anchor in ('theorem probes ', 'theorem from_probes ', 'end AtlasFrontier.ByLength.'):
        if text.count(anchor) != 1:
            raise ValueError(f'Cannot instrument {anchor}')
        text = text.replace(anchor, MARK + anchor)
    return sha256(src.encode()).hexdigest(), text


def collect(output):
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    subprocess.run(['lake', 'build'] + [f'ByLength.{m}{p}' for m in MODES for p in PERIODS],
                   cwd=HERE, env=env, check=True)
    for k in ('PATH', 'LEAN_PATH', 'LEAN_SYSROOT'):
        env[k] = subprocess.check_output(['lake', 'env', 'printenv', k], cwd=HERE,
                                         text=True, env=env).strip()
    version = subprocess.check_output(['lean', '--version'], cwd=HERE, text=True, env=env).strip()

    def measure(i, j, p, mode):
        digest, text = instrument(p, mode)
        start = datetime.now(timezone.utc).isoformat()
        load = round(os.getloadavg()[0], 2)
        result = subprocess.run(['lean', '-j1', '--stdin'], cwd=HERE, env=env, text=True,
                                input=text, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        marks = re.findall(r'^MARK (\d+) (\d+)$', result.stdout, flags=re.MULTILINE)
        if result.returncode or len(marks) != 3 or result.stdout.count('\n') != 3:
            raise ValueError(result.stdout)
        (a, x), (b, y), (c, z) = [tuple(map(int, row)) for row in marks]
        return [i, j, p, mode, digest, platform.system(), platform.machine(), version,
                start, load, b-a, c-b, c-a, y-x, z-y]

    for p in PERIODS:
        for mode in MODES:
            measure(0, 0, p, mode)
    with output.open('x') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(COLUMNS)
        for trial in design():
            writer.writerow(measure(*trial))
            stream.flush()


def audit(path):
    with path.open() as f:
        reader = csv.DictReader(f)
        data = list(reader)
        if reader.fieldnames != COLUMNS or len(data) != 36:
            raise ValueError('Unexpected schema or number of trials')
    if len({tuple(row[k] for k in ('platform', 'machine', 'lean')) for row in data}) != 1:
        raise ValueError('Host or version changed')
    stats = defaultdict(list)
    for row, (i, j, p, mode) in zip(data, design()):
        digest, _ = instrument(p, mode)
        if list(row.values())[:5] != [str(i), str(j), str(p), mode, digest]:
            raise ValueError('Wrong design or source digest')
        vals = [int(row[k]) for k in COLUMNS[-5:]]
        if min(vals) <= 0 or vals[0] + vals[1] != vals[2] or not isfinite(float(row['load1'])):
            raise ValueError('Invalid measurements')
        stats[p, mode].append(vals)
    print('Period Method     Median probes, criterion, total (ms), median total heartbeat ticks')
    for (p, mode), rows in stats.items():
        ms = [round(median(x) / 1e6, 2) for x in list(zip(*rows))[:3]]
        print(f'{p:6} {mode:10}', *ms, median(r[3]+r[4] for r in rows))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--run', type=Path, metavar='OUTPUT', help='measure into a fresh file')
    group.add_argument('--input', type=Path, default=DEFAULT, help='audit existing file')
    args = parser.parse_args()
    if args.run:
        collect(args.run)
    audit(args.run or args.input)
