"""Relink all three exact benchmark sources to the proved walk from blank."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_long_spacing import SPACINGS, START, STOP, WORD, jobs, tools_for
from audit import ALLOWED


def bridge(step):
    # The imports overlap deliberately. One namespace holds the benchmark's states,
    # the other the original checkpoints. No rewriting of either module is needed.
    lines = ['import Control', 'import LongSpacing',
             'open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay',
             f'open TurmiteLean.Highways.Frontier.{WORD} (band)',
             f'open AtlasFrontier.Mega16.{WORD}',
             'set_option autoImplicit false', 'set_option maxRecDepth 65536',
             'set_option maxHeartbeats 32000000']
    lines += [f'theorem same{t} : Control.at{t} = at{t} := rfl'
              for t in range(START+step, STOP, step)]
    lines += ['theorem measured_prefix : Segment grid (ant band) initial at16777216 16777216 :=',
              '  LongSpacing.complete Control.replay',
              '#print axioms Control.replay', '#print axioms measured_prefix', '']
    return '\n'.join(lines)


def verify():
    tools, path, _ = tools_for('LongSpacing')
    texts = {}
    for spec,text in jobs():
        step = spec[6]
        if spec[3:6] != (16760832, 16777216, 16384) or texts.setdefault(step, text) != text:
            raise ValueError('Inconsistent benchmark segment')
    if tuple(sorted(texts)) != SPACINGS:
        raise ValueError('Missing benchmark spacing')
    for step,text in sorted(texts.items()):
        with TemporaryDirectory(prefix='long-spacing-') as tmp:
            env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+path, LEAN_SYSROOT=str(tools.parent))
            for name,source in [('Control', text), ('Bridge', bridge(step))]:
                (Path(tmp)/f'{name}.lean').write_bytes(source.encode())
                result = subprocess.run([tools/'lean', '-o', f'{name}.olean', f'{name}.lean'],
                                        cwd=tmp, env=env, text=True, stdout=subprocess.PIPE)
                print(step, name, result.stdout.strip(), flush=True)
                result.check_returncode()
                replay = subprocess.run([tools/'leanchecker', '--verbose', name], cwd=tmp, env=env,
                                        check=True, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
                if replay.stdout.strip() != f'replaying {name}':
                    raise ValueError('Unexpected kernel replay report: ' + replay.stdout)
            for name in ('Control.replay', 'measured_prefix'):
                match = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]$",
                                  result.stdout, re.M)
                if not match or set(match[1].replace(',', ' ').split()) - ALLOWED:
                    raise ValueError('Missing or unexpected axiom dependencies for ' + name)


if __name__ == '__main__':
    verify()
