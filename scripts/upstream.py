"""Build the same bridge proofs directly against the two pinned original APIs.

Usage: python3 scripts/upstream.py [--out NEW_DIR] [--sources STAGED_DIR]
The original Lean 4.36 project is optional. It is never a package dependency.
"""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile
import time
from urllib.request import urlopen

from audit import ROOT, TARGETS, run, check_axioms

SRC = ROOT / 'TurmiteInterop'


def read_part(name, first, after):
    """Select an intact section, rejecting a missing boundary."""
    text = (SRC / (name + '.lean')).read_text()
    start = text.index(first)
    return text[start:text.index(after, start)].strip() + '\n\n'


def adapter():
    # Both originals predate the Lean module system. Use their original
    # types and helper lemmas instead of opening our namespaced models.
    return ''.join([
        'import TurmiteLean.Highways.Memory.Bound\n',
        'import TurmiteLean.Highways.Memory.Repeat\n',
        'import Steady\n\n',
        'set_option autoImplicit false\n',
        'open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory\n',
        'namespace TurmiteInteropNative\n',
        'variable {w : Word} {s : State} {N p n : Nat} {v : Cell}\n\n',
        read_part('Model', 'def PosPeriod ', '/-- The initial state'),
        read_part('Model', 'def point ', 'end TurmiteInterop'),
        read_part('Periods', 'private theorem direction_unique', 'end TurmiteInterop'),
        read_part('Bridge', 'theorem pair_point', 'end TurmiteInterop'),
        read_part('Speed', 'theorem sublinear_of_no_highway', 'end TurmiteInterop'),
        'end TurmiteInteropNative\n',
    ])


def download(url):
    for attempt in range(3):
        try:
            with urlopen(url, timeout=45) as response:
                return response.read()
        except OSError:
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def stage(dst, sources):
    with (ROOT / 'scripts/upstream.csv').open(newline='') as f:
        rows = list(csv.DictReader(f))
    if len(rows) != 32 or len({r['module_path'] for r in rows}) != len(rows):
        raise ValueError('Incomplete upstream manifest')
    for row in rows:
        relative = row['module_path']
        path = dst / relative
        if dst not in path.resolve().parents:
            raise ValueError(relative)
        url = 'https://raw.githubusercontent.com/{repository}/{commit}/{path}'.format(**row)
        data = (sources / relative).read_bytes() if sources else download(url)
        if sha256(data).hexdigest() != row['sha256']:
            raise ValueError('Upstream source mismatch: ' + relative)
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
    for name in ['LICENSE','docs/Boersma-MIT.txt','NOTICE.md']:
        (dst / name).parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT / name, dst / name)
    (dst/'lean-toolchain').write_text('leanprover/lean4:v4.36.0\n')
    (dst/'lakefile.toml').write_text('''name = "turmiteNative"
defaultTargets = ["TurmiteInteropNative"]

[[lean_lib]]
name = "TurmiteLean"

[[lean_lib]]
name = "Steady"

[[lean_lib]]
name = "TurmiteInteropNative"
''')
    (dst/'TurmiteInteropNative.lean').write_text(adapter())


def check(dst, sources):
    stage(dst, sources)
    run(dst, 'lake', 'build')
    names = [target.replace('TurmiteInterop.', 'TurmiteInteropNative.') for target in TARGETS]
    check_axioms(dst, ['TurmiteInteropNative'], names, '''example (w : TurmiteLean.Highways.Word) (s : TurmiteLean.Highways.State)
    (n : Nat) (h : w.turns.length = n+1)
    (v : TurmiteLean.Highways.Memory.Valid w s)
    (p : TurmiteLean.Highways.Memory.Painted s) :
    TurmiteLean.Highways.Memory.Highway w s ↔
      Steady.Highway (TurmiteInteropNative.machine w n) (TurmiteInteropNative.encode s n) :=
  TurmiteInteropNative.highway_iff h v p''')
    run(dst,'lake','env','leanchecker','--verbose','TurmiteInteropNative')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', type=Path, help='read pre-staged module paths offline')
    parser.add_argument('--out', type=Path, help='retain the project in a new directory')
    args = parser.parse_args()
    if args.out:
        dst = args.out.resolve()
        if ROOT == dst or ROOT in dst.parents:
            parser.error('Choose a new directory outside this checkout.')
        dst.mkdir()
        check(dst, args.sources)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp).resolve(), args.sources)
