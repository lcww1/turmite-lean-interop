"""Same-attempt Lake build products for Verify's short-cohort jobs.

The producers start clean. No role imports a cumulative module to build Rows.
Each consumer still runs the original Lake builds and scientific audits.
"""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ATLAS = ROOT / 'studies/atlas-cohort'
BUILD = ATLAS / '.lake/build'
EARLY = ('base', 'Short30', 'Short16', 'Short18', 'Short19')
LATE = ('Short350', 'Short508', 'Short700')
BASE = ('Short62', 'Short38', 'Short26', 'Short25', 'WrapCases', 'WrapLong',
        'GapWalk', 'GapReturn60', 'Sample128', 'Sample154')
# Explicit, non-cumulative targets. Each Rows imports its own Pilot.
EXTRA = {
    'Short30': ('Half', 'Rigid'),
    'Short16': ('Pairs', 'Rigid'),
    'Short18': ('Rigid',),
    'Short19': ('Rigid', 'Choices'),
    'Short350': (),
    'Short508': (),
    'Short700': ('Profile',),
    'ShortMillion': ('Edge', 'Witness'),
}


def targets(part):
    if part == 'base':
        return ('Short62', 'Short38', 'Sample128', 'Sample154')
    return tuple(f'{part}.{name}' for name in ('Rows', *EXTRA[part]))


def build(part):
    if part not in EXTRA:
        raise ValueError(part)
    suffix = '_million' if part == 'ShortMillion' else part.removeprefix('Short')
    for command in ([sys.executable, '-Bu', f'verify_short{suffix}.py', '--pilot'],
                    ['lake', 'build', *targets(part)]):
        print('+', *command, flush=True)
        subprocess.run(command, cwd=ATLAS, check=True)


def identity():
    def output(*args):
        return subprocess.check_output(args, cwd=ATLAS, text=True).strip()

    # The tree covers all imports, generators, data, manifests and CI code.
    sha = output('git', 'rev-parse', 'HEAD')
    if sha != os.environ['GITHUB_SHA']:
        raise ValueError('Checkout differs from workflow SHA')
    subprocess.run(['git', 'diff', '--exit-code', '--quiet', 'HEAD'], cwd=ROOT, check=True)
    return dict(sha=sha, tree=output('git', 'rev-parse', 'HEAD^{tree}'),
                run=os.environ['GITHUB_RUN_ID'], attempt=os.environ['GITHUB_RUN_ATTEMPT'],
                event=os.environ['GITHUB_EVENT_NAME'], repo=os.environ['GITHUB_REPOSITORY'],
                os=os.environ['RUNNER_OS'], arch=os.environ['RUNNER_ARCH'],
                lean=output('lean', '--version'), lake=output('lake', '--version'))


def files(root, part):
    """Allow only this producer's namespaces below the two Lake output roots."""
    owned = BASE if part == 'base' else (part,)
    for prefix in ('lib/lean', 'ir'):
        for top in (root / prefix).iterdir():
            if top.name.split('.')[0] not in owned:
                continue
            if top.is_symlink():
                raise ValueError(top)
            for path in top.rglob('*') if top.is_dir() else (top,):
                if path.is_symlink():
                    raise ValueError(path)
                if path.is_file():
                    yield path.relative_to(root)


def manifest(root, part, key):
    hashes = {}
    for rel in files(root, part):
        with (root / rel).open('rb') as f:
            hashes[str(rel)] = file_digest(f, 'sha256').hexdigest()
    for name in targets(part):
        for ext in ('.olean', '.trace'):
            path = 'lib/lean/' + name.replace('.', '/') + ext
            if path not in hashes:
                raise ValueError(f'Missing {path}')
    print(part, len(hashes), 'Lake files', sum(p.endswith('.olean') for p in hashes), 'modules')
    return dict(part=part, key=key, hashes=hashes)


def stage(part, dest, key):
    info = manifest(BUILD, part, key)
    dest.mkdir()
    for rel in info['hashes']:
        target = dest / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(BUILD / rel, target)
        except OSError:
            shutil.copyfile(BUILD / rel, target)
    (dest / 'manifest.json').write_text(json.dumps(info, sort_keys=True))


def restore(group, src, key):
    parts = EARLY
    if group not in ('early', 'all'):
        raise ValueError(group)
    if group == 'all':
        parts += LATE
        if key['event'] == 'workflow_dispatch':
            parts += ('ShortMillion',)
    expected = {}
    for part in parts:
        tier = 'early' if part in EARLY else 'late'
        expected[f"paths-{key['attempt']}-{tier}-{part}"] = part
    if {p.name for p in src.iterdir()} != set(expected):
        raise ValueError(f'Expected exactly {sorted(expected)}')

    pending = {}
    for name, part in expected.items():
        folder = src / name
        if folder.is_symlink() or any(p.is_symlink() for p in folder.rglob('*')):
            raise ValueError('Symlink in ' + name)
        info = manifest(folder, part, key)
        actual = {str(p.relative_to(folder)) for p in folder.rglob('*') if p.is_file()}
        if actual != set(info['hashes']) | {'manifest.json'}:
            raise ValueError('Unexpected files in ' + name)
        if json.loads((folder / 'manifest.json').read_text()) != info:
            raise ValueError('Stale or incomplete ' + name)
        for rel in info['hashes']:
            if rel in pending:
                raise ValueError('Overlapping outputs ' + rel)
            pending[rel] = folder / rel

    BUILD.mkdir(parents=True, exist_ok=False)
    for rel, path in pending.items():
        target = BUILD / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(path, target)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['build', 'stage', 'restore'])
    parser.add_argument('name')
    args = parser.parse_args()
    temp = Path(os.environ['RUNNER_TEMP'])
    if args.action == 'build':
        build(args.name)
    elif args.action == 'stage':
        stage(args.name, temp / 'paths-out', identity())
    else:
        restore(args.name, temp / 'paths-in', identity())
