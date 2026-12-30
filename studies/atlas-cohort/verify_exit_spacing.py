"""Relink each timed family to the blank walk and check every retained checkpoint.

The nine timed blocks import only Mega24.Shared. The additional bridge imports
the original control as well and compares snapshots by definitional equality.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_exit_spacing import (BLOCKS, EXIT, JOIN, NAMES, STOP, WORD, WORKERS,
                                    append, batch, interior, tools_for, variants)
from audit import ALLOWED

THEOREMS = ('AtlasFrontier.ExitSpacing.old_keys_rejected',
            'AtlasFrontier.ExitSpacing.rekey_witness', 'ExitTrial.transfer',
            'ExitTrial.complete', 'measured_exit', 'measured_prefix')


def bridge(step):
    early = append([f'ExitTrial.block{hi}' for _,hi in BLOCKS if hi <= EXIT])
    lines = [f'import {JOIN}', 'import ExitSpacing',
             'open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay',
             f'open TurmiteLean.Highways.Frontier.{WORD} (band)',
             f'open AtlasFrontier.Mega24.{WORD}',
             'set_option autoImplicit false', 'set_option maxRecDepth 65536',
             'set_option maxHeartbeats 32000000', 'set_option Elab.async false']
    lines += [f'theorem same{t} : ExitTrial.at{t} = at{t} := rfl'
              for lo,hi in BLOCKS for t in interior(lo, hi, step)]
    lines += [f'theorem measured_exit : (∀ t, t < {EXIT} → grid5.Inside (pos (ant band) blank t)) ∧',
              f'    pos (ant band) blank {EXIT} = (168,99) ∧',
              f'    ¬ grid5.Inside (pos (ant band) blank {EXIT}) :=',
              f'  ExitSpacing.first_exit {early}',
              f'theorem measured_prefix : Segment grid (ant band) initial at{STOP} {STOP} :=',
              '  ExitTrial.complete ExitSpacing.opening',
              *(f'#print axioms {name}' for name in THEOREMS), '']
    return '\n'.join(lines)


def audit(output):
    for name in THEOREMS:
        prefix = "^'" + re.escape(name) + "' "
        match = re.search(prefix+r"depends on axioms: \[([^\]]+)\]$", output, re.M)
        if match and not set(match[1].replace(',', ' ').split()) - ALLOWED:
            continue
        if not re.search(prefix+'does not depend on any axioms$', output, re.M):
            raise ValueError('Unexpected or missing axiom report for ' + name)


def emit(directory):
    """Write the exact Lean sources to a fresh directory for independent inspection."""
    directory.mkdir()
    for meta,texts in variants():
        step = meta[4]
        folder = directory/str(step)
        folder.mkdir()
        for name,text in {**texts, 'ExitBridge':bridge(step)}.items():
            (folder/f'{name}.lean').write_bytes(text.encode())
        print(folder, 'timed source SHA-256', meta[9])


def verify(workers):
    tools,path,_ = tools_for('ExitSpacing')
    for meta,texts in variants():
        step = meta[4]
        with TemporaryDirectory(prefix='exit-check-') as tmp:
            env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+path, LEAN_SYSROOT=str(tools.parent))
            def compile_one(name):
                (Path(tmp)/f'{name}.lean').write_bytes(texts[name].encode())
                result = subprocess.run([tools/'lean', '-o', f'{name}.olean', f'{name}.lean'],
                                        cwd=tmp, env=env, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
                if result.returncode or (result.stdout and name != 'ExitBridge'):
                    raise RuntimeError(name + ': ' + result.stdout[:1800])
                return result.stdout
            def replay(names):
                cmd = [tools/'leanchecker', '--verbose', *names]
                return batch(Path(tmp), dict(env, LEAN_NUM_THREADS=str(workers)), [cmd], names)
            if step == 512:
                replay(['ExitSpacing'])
            with ThreadPoolExecutor(max_workers=workers) as pool:
                list(pool.map(compile_one, NAMES))
            compile_one(JOIN)
            texts['ExitBridge'] = bridge(step)
            if texts['ExitBridge'].count('theorem same') != meta[6]:
                raise ValueError('Missing state comparisons')
            reports = compile_one('ExitBridge')
            print(step, meta[6], 'internal snapshots', meta[9], '\n'+reports, flush=True)
            audit(reports)
            _,_,peak,_ = replay(NAMES)
            print(step, workers, 'threads, block replay peak bytes', peak, flush=True)
            replay([JOIN])
            replay(['ExitBridge'])
            print(step, 'replayed all', len(texts), 'generated modules', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--workers', type=int, choices=range(1,WORKERS+1), default=4)
    modes.add_argument('--emit', type=Path, help='write Lean sources only, to a new directory')
    args = parser.parse_args()
    if args.emit:
        emit(args.emit)
    else:
        verify(args.workers)
