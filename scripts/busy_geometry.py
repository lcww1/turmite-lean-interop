"""Merlin's BusyAnt geometry, independently replayed by Codex. See docs/BusyAntGeometry.md."""
import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path

import certificate as cert
import import_busy as busy
from certificate import require

P = 104
CYCLE = "LLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRR"
LAST = [7, 18, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 55, 60, 63, 64, 65, 69, 70]
COUNTS = {33: 1, 35: 29, 36: 13, 38: 8, 39: 13, 40: 40, 64: 2, 65: 6}
NORTH = (0, 1)
BLOCKS_SHA256 = "f0ba0c5c25227bd9ff859fa3a1260a6ab7645359c66ea7ec606db9ca3c65b34c"
CONSTRUCTIONS_SHA256 = "b849706db35af0698f12d6e3697c96f20d895a2c224b5bb6aed6e362ef92919b"


def digest(value):
    return sha256(busy.encode(value)).hexdigest()


def rotate(word, i):
    return word[i:] + word[:i]


def canonical(word):
    rotations = [rotate(word, i) for i in range(len(word))]
    require(len(set(rotations)) == len(word), "imprimitive cycle")
    first = min(rotations)
    return first, (-rotations.index(first)) % len(word)


def turn(h, dark):
    dx, dy = h
    return (-dy, dx) if dark else (dy, -dx)


def path(word):
    x = y = 0
    h = NORTH
    sites = []
    for r in word:
        sites.append((x, y))
        h = turn(h, r == "L")
        x, y = x + h[0], y + h[1]
    require(h == NORTH and (x or y), "not a closed-heading highway block")
    return sites, (x, y)


def last_indices(sites, v):
    # Same block requires i > j. A strictly later copy starts at x + v.
    dx, dy = v
    require(dx or dy, "zero shift")
    return [j for j, z in enumerate(sites)
            if z not in sites[j+1:] and
            not any(cert.on_ray(z, (x+dx, y+dy), v) for x, y in sites)]


def winding_test(word, v):
    turns = word.count("R") - word.count("L")
    require(set(word) <= {"L", "R"} and word and turns % 4 == 0, "open heading")
    require(any(v), "zero shift")
    return gcd(len(word), *v, turns // 4) == 1


def ray_reset(before, after, sites, v):
    # Independent of import_busy.reset. Project onto v and its perpendicular.
    dx, dy = v
    norm = dx*dx + dy*dy

    def key(x, y):
        dot = x*dx + y*dy
        return (x*dy - y*dx, dot % norm), dot

    first = {}
    for cell in sites:
        line, d = key(*cell)
        first[line] = min(d, first.get(line, d))
    for z in before ^ {(x-dx, y-dy) for x, y in after}:
        line, d = key(*z)
        if line in first and d >= first[line]:
            return False
    return True


def replay(row):
    """Use unit vectors, independent of the importer's heading and quotient tables."""
    T = row["steps"]
    require(T >= 2, "need two preceding moves")
    black = set(map(tuple, row["black"]))
    x = y = 0
    dx, dy = NORTH
    trace = []
    for i in range(T + P + 1):
        z = (x, y)
        dark = z in black
        if i >= T - 2:
            trace.append((x, y, cert.DIRECTIONS.index((dx, dy)), int(dark)))
            if i == T:
                before = black.copy()
            if i == T + P:
                break
        if dark:
            black.remove(z)
            dx, dy = -dy, dx
        else:
            black.add(z)
            dx, dy = dy, -dx
        x, y = x + dx, y + dy
    return trace, before, black


def analyse(row):
    trace, before, after = replay(row)
    pairs = [[trace[i], trace[i+P]] for i in range(3)]
    (a, b), (c, d), (e, f) = pairs
    v = f[0]-e[0], f[1]-e[1]
    require(tuple(map(abs, v)) == (2, 2) and e[2:] == f[2:], "anchor")
    require(cert.agrees(c, d, v, 2) and (d[2]-c[2]) % 4 == 2 and c[3] != d[3], "T-1")
    dx, dy = cert.DIRECTIONS[c[2]]
    require((b[0]-a[0], b[1]-a[1]) == (v[0]+2*dx, v[1]+2*dy), "T-2")
    sites = [z[:2] for z in trace[2:-1]]
    require(ray_reset(before, after, sites, v), "unresolved ray reset")
    word = "".join("RL"[z[3]] for z in trace[2:-1])
    cycle, phase = canonical(word)
    require(cycle == CYCLE and (phase-1) % P in LAST, "cycle or entry")
    require(len(after)-len(before) == word.count("R")-word.count("L") == 12, "gain")
    require(winding_test(word, v), "winding inconclusive")
    return v, phase, pairs, sites


def census(rows, lean=None):
    """Optionally emit actual chronological blocks for the library checker."""
    require(len(rows) == 112, "snapshot size")
    evidence, counts = [], Counter()
    if lean:
        lean.write("import TurmiteInterop.LeastTranslation\nopen TurmiteInterop.Itinerary\n")
    for number, row in enumerate(rows, 1):
        v, phase, pairs, sites = analyse(row)
        counts[phase] += 1
        evidence.append([number, row["steps"], v, phase, pairs, digest(sites)])
        if lean:
            lean.write(f"-- Record {number}, T={row['steps']}\n"
                       f"example : checkLeast {sites} {v} 104 = true := by decide +kernel\n")
    require(counts == COUNTS, "entry histogram")
    moves = sum(row["steps"] + P for row in rows)
    require(moves == 108215107, "move count")
    return evidence


def rewind(z, h, black, k):
    """Undo k binary steps. A black post-write cell means the forward turn was R."""
    x, y = z
    for _ in range(k):
        x, y = x - h[0], y - h[1]
        h = turn(h, (x, y) in black)
        black.symmetric_difference_update({(x, y)})
    return dict(profile=cert.PROFILE, word="RL", ant=[x, y], heading=cert.DIRECTIONS.index(h),
                paint=[[a, b, 1] for a, b in sorted(black)])


def at_phase(trace, before, j):
    i = (j - 40) % P
    black = before.copy()
    for row in trace[2:2+i]:
        black.symmetric_difference_update({row[:2]})
    x, y, h, colour = trace[2+i]
    require(((x, y) in black) == colour, "reference tape")
    return (x, y), h, black


def canonical_paint(trace, before):
    """At T+64, centre, rotate to north and retain only paint on future rays."""
    (x, y), h, black = at_phase(trace, before, 0)
    sites, v = path(CYCLE)
    paint = []
    for a, b in black:
        i, j = a-x, b-y
        for _ in range(h):
            i, j = -j, i
        if any(cert.on_ray((i, j), cell, v) for cell in sites):
            paint.append((i, j))
    return sorted(paint)


def construct(trace, before, j, k=100):
    (x, y), h, black = at_phase(trace, before, j)
    black.symmetric_difference_update({(x, y)})
    return rewind((x, y), cert.DIRECTIONS[(h+2) % 4], black, k)


def probe(seed, observable, t):
    claim = dict(kind="translates", observable=observable, period=P, shift=[2, 2], T=t)
    evidence = dict(kind="replay-from-start", method="forward-rays-v1", anchor=101)
    raw = busy.encode(dict(seed, claim=claim, evidence=evidence))
    report = cert.report(raw)
    require(report["sha256"] == sha256(raw).hexdigest() and
            report["anchor"] == 101 and report["method"] == evidence["method"], "report")
    return report


def constructions():
    """Return compact evidence. Seed digest includes starting pose and sorted paint."""
    sites, v = path(CYCLE)
    require(v == (2, -2) and last_indices(sites, v) == LAST, "last departures")
    trace, before, _ = replay(dict(black=[[-1, 2]], steps=46181))  # tomarigi, record 1
    require(canonical("".join("RL"[r[3]] for r in trace[2:-1])) == (CYCLE, 40), "record 1")
    results = []
    for j in LAST:
        seed = construct(trace, before, j)
        observations, _, _ = cert.replay(seed, 205, 101)
        ref = trace[2+(j-40) % P]
        require(observations[100] == (*ref[:2], (ref[2]+2) % 4, 1-ref[3]), "rewind")
        word = "".join("RL"[r[3]] for r in observations[101:205])
        require(word == rotate(CYCLE, (j+1) % P), "wrong continuation")
        reports = []
        for obs, onset in (("position", 100), ("pose", 101), ("observation", 101)):
            good, bad = probe(seed, obs, onset), probe(seed, obs, onset-1)
            require(good["result"] == "verified-infinite", "entry")
            pair = [observations[onset-1], observations[onset-1+P]]
            require(bad["result"] == "counterexample" and bad["t"] == onset-1 and
                    bad["pair"] == pair and not cert.agrees(*pair, (2, 2), cert.OBSERVABLES[obs]),
                    "previous clock")
            require(good["replayed"] == bad["replayed"] == [0, 205], "reader telemetry")
            reports.append([obs, onset, good["sha256"], bad["sha256"], pair])
        results.append([j, (j+1) % P, len(seed["paint"]), digest(seed), reports])
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("output", type=Path, help="fresh directory for the geometry evidence")
    args = parser.parse_args()
    rows = busy.read_starts(args.snapshot, busy.SHA256)
    args.output.mkdir()
    with (args.output / "CheckBlocks.lean").open("w", encoding="utf-8", newline="\n") as lean:
        records = census(rows, lean)
    examples = constructions()
    for name, data, expected in (("blocks", records, BLOCKS_SHA256),
                                 ("constructions", examples, CONSTRUCTIONS_SHA256)):
        require(digest(data) == expected, f"unexpected {name} evidence")
        (args.output / (name + ".json")).write_bytes(busy.encode(data))
        print(name, len(data), digest(data))
    print("moves", sum(row["steps"] + P for row in rows))
    print("entry phases", sorted(Counter(r[3] for r in records).items()))
    print("gain 12, winding 3, gcd 1 for every block")
    print("last departures", LAST)
    print("black cells", min(e[2] for e in examples), max(e[2] for e in examples))
    print("canonical paint", canonical_paint(*replay(rows[0])[:2]))


if __name__ == "__main__":
    main()
