"""Numerical predictions for the next roster. No change to the proof ledger."""
import csv
from pathlib import Path

from generate_profiles import conflicts, hull, run
from verify_gap_blank import schedule
from verify_gap_return import rectangle, step

HERE = Path(__file__).resolve().parent


def read(name):
    with (HERE / name).open() as src:
        return {r["rule"]: r for r in csv.DictReader(src)}


def inspect(row, m, loss, recovery, corner, mark, phase):
    """Check each failed start and one working neighbour on either side."""
    word = row["rule"]
    t, lag = int(row["T"]), m * int(row["p"])
    dx, dy = m * int(row["dx"]), m * int(row["dy"])
    if not dx < 0 < dy:
        raise ValueError("This sweep bound assumes northwest drift")
    path, left, pose, right, end = run(word, t + loss - 1, lag)
    for i in range(loss - 1, recovery + 1):
        if end != (pose[0]+dx, pose[1]+dy, pose[2]):
            raise ValueError((word, m, i, "pose"))
        a, b, width, height = hull(path)
        east, north = a + width - 1, b + height - 1
        # Beyond this bound, either the east or the south edge misses
        # the mismatch. Check every earlier copy, including copy zero.
        hits = set()
        for x, y in conflicts(left, right, dx, dy):
            last = min((east-x)//(-dx), (y-b)//dy)
            for j in range(last + 1):
                if a <= x-j*dx <= east and b <= y-j*dy <= north:
                    hits.add((j, (x, y), left.get((x, y), 0), right.get((x+dx, y+dy), 0)))
        failed = loss <= i < recovery
        actual = {"NE": (east, north), "SW": (a, b)}[corner]
        expected = {(0, mark, phase, 0)} if failed else set()
        if hits != expected or (failed and actual != mark):
            raise ValueError((word, m, i, actual, hits))
        if rectangle(word, pose, {z: c for z, c in left.items() if c}, lag, dx, dy) == failed:
            raise ValueError((word, m, i, "independent rectangle test"))
        path = path[1:] + [end[:2]]
        pose, end = step(word, pose, left), step(word, end, right)
    print(word, m, t+loss, t+recovery-1, corner, mark, phase, "numerical only")


if __name__ == "__main__":
    roster, bands = read("next-19.csv"), read("gap-blank.csv")
    cases = {(w, m, lo, hi) for w in roster
             for m, spans in schedule(bands[w]["schedules"]).items() for lo, hi in spans[1:]}
    proposed = {
        ("LLLLLRRRLLL", 3, 161, 185): ("NE", (-30, 14), 1),
        ("LLLLLRRRLLL", 4, 297, 321): ("NE", (-32, 18), 1),
        ("LLRLRRLLLLLLRL", 15, 470, 516): ("SW", (-42, 66), 2),
    }
    if cases != proposed.keys():
        raise ValueError(cases)
    for w, m, lo, hi in sorted(cases):
        inspect(roster[w], m, lo, hi, *proposed[w, m, lo, hi])
