"""Shared proof audit for the packaged and upstream builds."""
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
CONFIG = json.loads((ROOT / 'comparator.json').read_text())
TARGETS = CONFIG['theorem_names']


def run(cwd, *args, **kwargs):
    env = os.environ.copy()
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'ELAN_TOOLCHAIN'):
        env.pop(key, None)
    started = time.monotonic()
    try:
        result = subprocess.run(args, cwd=cwd, env=env, check=True, text=True, **kwargs)
    finally:
        if (env.get('LIBRARY_TIMINGS') == '1' and env.get('GITHUB_STEP_SUMMARY')
                and Path(cwd).resolve() == ROOT and args[:1] == ('lake',)
                and (args[1:2] == ('build',) or args[1:3] == ('env', 'leanchecker'))):
            label = 'Root build' if args[1] == 'build' else 'Kernel replay'
            with open(env['GITHUB_STEP_SUMMARY'], 'a') as out:
                print(f'- {label} took {time.monotonic() - started:.1f} seconds', file=out)
    if env.get('ATLAS_CAPTURE') == '1' and result.stdout is not None:
        from atlas_ledger import record
        record(cwd, args, result.stdout)
    return result


def check_axioms(cwd, imports, names, example=''):
    """Fail on any missing report, unrecognised output or nonstandard axiom."""
    source = ''.join(f'import {mod}\n' for mod in imports)
    source += ''.join(f'#print axioms {name}\n' for name in names)
    result = run(cwd, 'lake', 'env', 'lean', '--stdin', input=source + example + '\n',
                 stdout=subprocess.PIPE)
    print(result.stdout, end='')
    for name in names:
        match = re.search(r"^'" + re.escape(name) +
                          r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                          result.stdout, re.M)
        if not match:
            raise ValueError('No axiom report for ' + name)
        used = set((match[1] or '').replace(',', ' ').split())
        if used - ALLOWED:
            raise ValueError(f'{name} uses unexpected axioms: {used - ALLOWED}')
