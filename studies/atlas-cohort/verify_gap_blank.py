"""Audit GapBlank proofs and the independent numerical checks in GAP-BLANK.md."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from generate_gap_types import ALL_CASES, extract
from generate_profiles import hull, run as simulate
from verify_frontier import HERE, check_axioms, run
from verify_gap_return import step
from verify_gaps import INPUT

RETURN = "LLLRLLRLRRRLRRLL"
LAST = "LRLRRLRRRLLLLRL"
SHORT = "LLLLLLRRLRRR"
FOUR = ALL_CASES["Four"][0]


def proofs(fresh):
    run(HERE, "lake", "build", "GapBlank")
    names = ["GapBlank."+s for s in (
        "multiple", "scaled", "consecutive", "stable", "rescale", "neighbours",
        "regular_rays", "criterion", "forward_closed", "moves", "forward", "later",
        "capture", "off_blank", "permanent", "finite_bound", "threshold", "no_late_gap")]
    names += ["Diagonal.from_replay", "LLRL.primitive", "LLRL.exterior", "LLRL.solver",
              "LLRL.multiples", "LLRL.interrupted_iff"]
    names += ["Four."+s for s in (
        "distant", "ray", "finite_box", "patch40", "patch41first", "patch41second")]
    tests = """
namespace AtlasFrontier.LastFailure.LLRL
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
example : ¬ Interrupted 7 := by rw [interrupted_iff _ (by decide)]; decide
example : Interrupted 8 := by rw [interrupted_iff _ (by decide)]; decide
example : ¬ Interrupted 11 := by rw [interrupted_iff _ (by decide)]; decide
-- Removing an extremal mark fails the finite boundary test.
example : axis.inspect grid at256241 broad ⟨-48,50,112,22⟩ marks.tail = false :=
  by decide +kernel
-- The table checker rejects the proposed early stabilization at three.
example : Diagonal.Band.check ⟨3,0,[(0,1161)]⟩ axis marks plan 384 43 6 = false :=
  by decide +kernel
end AtlasFrontier.LastFailure.LLRL
"""
    check_axioms(HERE, ["GapBlank"], ["AtlasFrontier.LastFailure."+s for s in names], tests)
    exported = run(HERE, "lake", "env", "lean", "--run", "GapBandsExport.lean",
                   stdout=subprocess.PIPE).stdout
    if exported != (HERE/"llrl-bands.csv").read_text():
        raise ValueError("LLRL interval export differs from Lean")
    if fresh:
        run(HERE, "lake", "env", "leanchecker", "--fresh", "--verbose", "GapBlank")


def schedule(text):
    out = {}
    for entry in text.split():
        key, *parts = entry.split(":")
        m = int(key)
        spans = [tuple(map(int, pair.split("-"))) for pair in parts]
        if (not spans or spans[0][0] != 0 or m <= max(out, default=0)
                or (m > 1 and len(spans) == 1) or spans[0][1] < 0
                or any(not b < c < d for (_, b), (c, d) in zip(spans, spans[1:]))):
            raise ValueError(entry)
        out[m] = spans
    return out


def records(scan):
    with (HERE/"gap-scan.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    data = "".join(" ".join(r[k] for k in ("rule", "T", "p", "dx", "dy"))+"\n" for r in rows)
    if sha256(data.encode()).hexdigest() != INPUT:
        raise ValueError("Changed sample")
    report = HERE/"gap-blank.csv"
    with report.open() as stream:
        results = list(csv.DictReader(stream))
    if len(rows) != 3931 or len(rows) != len(results):
        raise ValueError("Wrong row count")
    if scan:
        with TemporaryDirectory() as folder:
            exe = str(Path(folder)/"scan")
            run(HERE, "c++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                "gap_blank.cpp", "-o", exe)
            out = run(HERE, exe, input=data, stdout=subprocess.PIPE).stdout
            if out != report.read_text().partition("\n")[2]:
                raise ValueError("All-multiplier scan differs")
            print("Replayed all 3,931 numerical entrances", flush=True)

    totals = Counter()
    gaps = {}
    examples = {}
    for r, row in zip(rows, results):
        w, t, p = r["rule"], int(r["T"]), int(r["p"])
        if w != row["rule"] or w in gaps:
            raise ValueError(w)
        sched = schedule(row["schedules"])
        limit = int(row["limit"])
        if (limit < 1 or 1 not in sched or int(row["defects"]) < 0 or int(row["cycles"]) < 0
                or any(b > int(row["cycles"])*p for spans in sched.values() for _, b in spans)):
            raise ValueError(row)
        first = " ".join(f"{a+t}-{b+t-1}" for a, b in sched[1] if a < b)
        if first != r["failures"] or len(sched[1])-1 != int(r["gaps"]):
            raise ValueError("Base lag mismatch at "+w)
        gaps[w] = [m for m, spans in sched.items() if len(spans) > 1]
        if any(m >= limit for m in gaps[w]):
            raise ValueError("Gap at or beyond computed bound for "+w)
        primitive = w not in (w+w)[1:-1]
        if gaps[w]:
            totals["any", primitive] += 1
            if gaps[w][0] == 1:
                totals["base", primitive] += 1
            if any(b-a > 1 for a, b in zip(gaps[w], gaps[w][1:])):
                totals["return", primitive] += 1
        if w in ("LLRL", SHORT, FOUR, RETURN, LAST):
            examples[w] = (w, t, p, int(r["dx"]), int(r["dy"]), sched)
    if totals != {("any", True): 96, ("any", False): 6, ("base", True): 15,
                  ("base", False): 6, ("return", True): 50, ("return", False): 1}:
        raise ValueError(totals)
    runs = [(b-a-1, w, a, b) for w, gs in gaps.items() for a, b in zip(gs, gs[1:])]
    if (max(runs) != (92, RETURN, 90, 183)
            or max((m, w) for w, gs in gaps.items() for m in gs) != (230, LAST)
            or gaps["LLRL"] != [1, 2, 8, 9, 10] or gaps[SHORT] != [24, 26, 32, 60]
            or gaps[FOUR] != [1, 2, 3, 4, 5, 6, 7, 40, 41]):
        raise ValueError("Unexpected interrupted multipliers")
    print("3,931 base schedules match. Gaps at some multiplier on 102 rows, "
          "including 96 primitive. Returns on 51, including 50 primitive.", flush=True)
    return examples


def four_local(observed):
    if extract("Four", observed) != (HERE/"GapTypes/FourData.lean").read_text():
        raise ValueError("Changed Four local entrance")
    # simulate retains every visited key, including sites now at phase zero.
    board = observed[1]
    if any(x >= 75 and y <= -443 for x, y in board):
        raise ValueError("A pre-entrance departure entered the far quadrant")
    marks = [(81, -323), (87, -327), (87, -326), (88, -327), (91, -329)]
    if any(board.get(z, 0) != 2 for z in marks):
        raise ValueError("Unexpected Four mark")
    boxes = [(-45, -453, 126, 131), (-44, -455, 127, 132), (-42, -459, 129, 134),
             (-41, -461, 130, 134), (-38, -464, 129, 136), (-38, -464, 130, 135)]
    exterior = set()
    for l, b, u, v in boxes:
        for x in range(l, l+u):
            for y in range(b, b+v):
                k = min((x+89)//3, (-279-y)//3)
                if k < 0 or x-3*k > -77 or y+3*k < -296:
                    exterior.add((x, y))
    if any(board.get(z, 0) for z in exterior):
        raise ValueError("Four clearance failed")
    print("Four numerical checks passed for the local entrance, history bound,",
          len(exterior), "exterior cells and five phase-two marks", flush=True)


def direct(path, diff, m, p, u, v):
    # Compute all tight mp-departure hulls from the literal path. The
    # intersection [p,mp) is common to every window and can be folded once.
    common = []
    if m > 1:
        l, b, width, height = hull(path[p:m*p])
        common = [(l, b), (l+width-1, b+height-1)]
    boxes = (hull(path[i:p]+common+path[m*p:m*p+i]) for i in range(p))
    pieces = []
    i = 0
    for (l, b, width, height), group in groupby(boxes):
        stop = i + sum(1 for _ in group)
        bad = set()
        for a, c in diff:
            # Enumerate contacts with the actual m-lag comparison field.
            k = min((a-l)//u, (c-b)//v)
            while k >= 0 and a-k*u < l+width and c-k*v < b+height:
                bad.update(range(k, -1, -m))
                k -= 1
        pieces.extend((i+k*p, stop+k*p) for k in bad)
        i = stop
    out = []
    for i, j in sorted(pieces):
        if out and out[-1][1] == i:
            out[-1] = out[-1][0], j
        else:
            out.append((i, j))
    return out


def numerical(example, targets):
    w, t, p, dx, dy, sched = example
    observed = simulate(w, t, p)
    if w == FOUR:
        four_local(observed)
    base, start, pose, _, _ = observed
    # Restrict to the forward quadrant only after comparing the repeated
    # path to the first period below. Neither projection nor a defect
    # field is used to simulate the underlying board.
    sx, sy = (1 if dx > 0 else -1), (1 if dy > 0 else -1)
    u, v = abs(dx), abs(dy)
    l, b, _, _ = hull([(x*sx, y*sy) for x, y in base])
    board = {z: c for z, c in start.items() if c}
    entrance = {(x*sx, y*sy): c for (x, y), c in board.items() if x*sx >= l and y*sy >= b}
    path, reads = [], []
    for j in range(max(targets)+1):
        for i, (a, c) in enumerate(base):
            x, y, h = pose
            value = (board.get((x, y), 0), h)
            if j == 0:
                reads.append(value)
            if (x, y) != (a+j*dx, c+j*dy) or value != reads[i]:
                raise ValueError(("Observation mismatch", w, j, i))
            path.append((x*sx, y*sy))
            pose = step(w, pose, board)
        m = j
        if m in targets:
            # The previous endpoint is exactly T+mp, before this lookahead.
            later = {(a-m*u, c-m*v): z for (a, c), z in previous.items()
                     if a >= l+m*u and c >= b+m*v}
            diff = {z for z in entrance.keys() | later.keys() if entrance.get(z) != later.get(z)}
            actual = direct(path, diff, m, p, u, v)
            predicted = sched.get(m)
            if predicted and predicted[0] == (0, 0):
                predicted = predicted[1:]
            if (predicted is None and any(a > 0 for a, _ in actual)) or (
                    predicted is not None and actual != predicted):
                raise ValueError((w, m, actual, predicted))
        if m+1 in targets:
            previous = {(a*sx, c*sy): z for (a, c), z in board.items()
                        if a*sx >= l and c*sy >= b}
    print(w, len(targets), "independent m-lag fields checked", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--numerical", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    proofs(args.fresh)
    examples = records(args.scan)
    if args.numerical:
        for key, targets in [
            ("LLRL", range(1, 13)), (SHORT, range(1, 72)), (FOUR, range(1, 44)),
            (RETURN, range(1, 197)), (LAST, (1, 91, 160, 228, 229, 230, 231, 282))]:
            numerical(examples[key], targets)
