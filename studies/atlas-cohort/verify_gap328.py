"""Reproduce the blank period-328 proof, the first gap, and the separation cut."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from generate_gap328 import FRAME, HERE, WORD, T, P, files
from verify_frontier import check_axioms, run
from verify_gap_blank import numerical
from verify_gaps import COMMON
from verify_short30 import export, records
from verify_short62 import validate
from verify_twelve import ARCHIVE

EXAMPLES = """
namespace AtlasFrontier.Gap328
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open TurmiteInterop.Itinerary
set_option autoImplicit false
attribute [local irreducible] orbit TurmiteInterop.walk

example : Classified band TurmiteInterop.blank 508401 328 1 true := classified
example (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 0 < q ∧ 328 ∣ q ∧ v = scale (2,-2) (q/328) ∧
      ((q = 328 ∧ 508723 ≤ S ∧ S < 508773) ∨ 509045 ≤ S) := spectrum S q v
example (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ 508723 ≤ S ∧ (S < 508773 ∨ 509045 ≤ S) :=
  passing S
example (S : Nat) : Gap available 508401 S ↔ S = 508773 := unique_gap S
example (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 508401 S ↔ m = 1 ∧ S = 508773 := multiplier_gap m S hm
example (m S : Nat) (hm : 0 < m) (lo : 508723 ≤ S) (hi : S < 509045) :
    Pass m S ↔ S < 508773 ∧ m = 1 := from_mark S m lo hi hm
example (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 509045 ≤ S := common S
example : ∃ h : Plan (ant band) TurmiteInterop.blank,
    h.N = 508401 ∧ h.p = 328 ∧ h.v = (2,-2) ∧
    (∀ K, h.Clear K ↔ 509413 ≤ K) ∧
    ∀ K, 509413 ≤ K → h.MinimumVisits K 1 := sharp
example : ∃ h : Plan (ant band) TurmiteInterop.blank,
    h.N = 508400 ∧ h.p = 328 ∧ h.v = (2,-2) ∧
    (∀ K, h.Clear K ↔ 509413 ≤ K) ∧
    ∀ K, 509413 ≤ K → h.MinimumVisits K 1 := sharp_position
example : Short16.Entry := result
end AtlasFrontier.Gap328
"""


def sources():
    expected = dict(files())
    walk = set((HERE / 'Walk328').rglob('*.lean'))
    study = set((HERE / 'Gap328').rglob('*.lean')) | {HERE / 'Gap328.lean'}
    if len(walk) != 34 or set(expected) != walk | {HERE / 'Gap328/Terminal.lean'}:
        raise ValueError('Unexpected replay module list')
    for path, text in expected.items():
        if text != path.read_text():
            raise ValueError(f'Regenerate {path.name} with generate_gap328.py')
    names = ['AtlasFrontier.Gap328.result']
    for path in sorted(walk | study):
        text = path.read_text()
        if re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe)\b', text):
            raise ValueError(f'Unexpected declaration or tactic in {path}')
        namespace, = re.findall(r'^namespace (\S+)', text, re.M)
        names += [f'{namespace}.{n}' for n in re.findall(r'^theorem (\w+)', text, re.M)]
    return walk, study, names


def kernel(group, paths):
    expected = {'.'.join(path.relative_to(HERE).with_suffix('').parts) for path in paths}
    raw = run(HERE, 'lake', 'env', 'leanchecker', '--verbose', group,
              stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
    print(raw, end='')
    actual = re.findall(r'^replaying (\S+)', raw, re.M)
    if sorted(expected) != sorted(actual):
        raise ValueError(f'Expected exactly {len(expected)} replays in {group}')


def decider(script):
    """Cross-check a supplied copy of the pinned McNamara script in both orientations."""
    if script.is_dir():
        script = script / ARCHIVE / 'scripts/decide.py'
    source = script.read_bytes()
    if sha256(source).hexdigest() != 'c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7':
        raise ValueError('Unexpected upstream checker')
    tests = f"""
times = [(s, 508723 <= s < 508773 or 509045 <= s) for s in range(508400,509374)]
test('{WORD}', 328, (2,-2), times, (1,-1))
"""
    with TemporaryDirectory() as tmp:
        Path(tmp, 'decide.py').write_bytes(source)
        run(tmp, sys.executable, '-I', '-B', '-c', COMMON+tests)


def cross_check():
    """Read all six dense checkpoints and compare against a fresh literal simulation."""
    scan, = (r for r in records('gap-scan.csv') if r['rule'] == WORD)
    blank, = (r for r in records('gap-blank.csv') if r['rule'] == WORD)
    if (scan['failures'] != '508401-508722 508773-509044' or
            blank['schedules'] != '1:0-322:372-644'):
        raise ValueError('Unexpected numerical gap schedule')
    n, west, south, width, height = FRAME
    text = (HERE / 'Gap328/Terminal.lean').read_text()
    saved = {int(t): (complex(int(x),int(y)), face, int(bits,16))
             for t,x,y,face,bits in re.findall(
                 r'^def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.(\w+),0x([a-f0-9]+)⟩',
                 text, re.M)}
    if set(saved) != {n, T-1, T, n+P, T-1+P, T+P}:
        raise ValueError('Missing checkpoint')
    z, heading = 0j, 1j
    pose = {1j:'north', 1:'east', -1j:'south', -1:'west'}
    cells, early, recent = {}, {}, {}
    for t in range(509413+P):
        if t <= T+P:
            early[z] = t
        if t >= T:
            recent[t] = z
        if t in saved:
            packed = 0
            for point, a in cells.items():
                x, y = int(point.real)-west, int(point.imag)-south
                if not (0 <= x < width and 0 <= y < height):
                    raise ValueError(f'Outside the frame at {t}')
                packed |= a << (4*(x+width*y))
            if (z, pose[heading], packed) != saved[t]:
                raise ValueError(f'Wrong checkpoint at {t}')
        c = cells.get(z,0)
        if c+1 < len(WORD):
            cells[z] = c+1
        else:
            del cells[z]
        heading *= 1j if WORD[c] == 'L' else -1j
        z += heading
    last = max(t for t, point in recent.items() if point in early)
    if (last, recent[last], early[recent[last]]) != (509412, 62-62j, 508656):
        raise ValueError('Wrong final overlap in the comparison window')
    for t in range(508723,509046):
        positions = [recent[t+i] for i in range(P)]
        actual = min(z.real for z in positions), min(z.imag for z in positions)
        wanted = 48+(t >= 509045), -65-(t >= 508773)-(t >= 508963)
        if actual != wanted:
            raise ValueError(f'Wrong corner at {t}')
    print('Six complete boards, final overlap and 323 successive corners checked')


def audit(args):
    walk, study, names = sources()
    run(HERE, 'lake', 'build', 'Gap328', 'Short16.Emit')
    check_axioms(HERE, ['Gap328'], names, EXAMPLES)
    rows = export('Gap328Export', 'gap328-verified.csv')
    # validate uses this historical field for the delay in the export.
    # A Short16.Entry records the FIRST success, here 322, not permanence (644).
    roster = [dict(rule=WORD, T=T, p=P, dx=2, dy=-2, minimum=1, permanent_delay=322,
                   box_runs=9, run_bound=9, replay=T+P)]
    validate(rows, atlas=args.atlas, roster=roster)
    cross_check()
    schedules = {m: [(0,644)] for m in range(2,9)}
    schedules[1] = [(0,322),(372,644)]
    numerical((WORD, T, P, 2, -2, schedules), set(schedules))
    if args.decider:
        decider(args.decider)
    kernel('Gap328', study)
    if not args.skip_prefix_replay:
        kernel('Walk328', walk)
    count = len(study) + (0 if args.skip_prefix_replay else len(walk))
    print(f'{WORD}: {len(names)} axiom reports, {count} modules replayed, one export verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas', type=Path, help='Atlas highways.csv at 538579e')
    parser.add_argument('--decider', type=Path, help='archived, unmodified decide.py or its checkout')
    parser.add_argument('--skip-prefix-replay', action='store_true',
                        help='omit only the extra leanchecker replay of the Walk328 prefix')
    audit(parser.parse_args())
