"""Check nasqret/langton busy.json starts and write ordinary draft-2 certificates."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import certificate as cert
from certificate import require

REVISION = "af5545061095d195a8733f2e0087eaacfc4a03dd"
SOURCE = f"https://github.com/nasqret/langton/blob/{REVISION}/data/busy.json"
SHA256 = "63b0cf0898eab24f9c9d3ce951e12ee896f1e2643228600314037b40e8cd9939"
PERIOD = 104
MAX_BYTES = 1 << 20
MAX_STEPS = 4_000_000
MAX_TOTAL = 150_000_000
MAX_BLACK = 100_000


def read_starts(path, digest):
    with path.open("rb") as f:
        raw = f.read(MAX_BYTES + 1)
    require(len(raw) <= MAX_BYTES, "file budget")
    require(hashlib.sha256(raw).hexdigest() == digest, "unexpected busy.json SHA-256")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=cert.unique_object,
                      parse_int=cert.integer, parse_float=cert.reject_number,
                      parse_constant=cert.reject_number)
    allowed = {"about", "asked", "columns", "rows", "exact", "counting", "starts"}
    require(isinstance(data, dict) and data.keys() <= allowed, "expected a busy.json object")
    rows = data.get("starts")
    require(isinstance(rows, list) and 1 <= len(rows) <= 512, "expected 1 to 512 starts")
    seen = set()
    for number, row in enumerate(rows, 1):
        try:
            keys = {"black", "steps", "by", "when", "source"}
            require(isinstance(row, dict) and row.keys() in (keys, keys | {"after"}),
                    "unexpected or missing start fields")
            for key in row.keys() - {"black", "steps"}:
                require(isinstance(row[key], str) and row[key].strip(), f"invalid {key}")
            require(type(row["steps"]) is int and 1 <= row["steps"] <= MAX_STEPS,
                    "invalid steps or replay budget exceeded")
            cells = row["black"]
            require(isinstance(cells, list) and len(cells) <= 64, "expected at most 64 black cells")
            for cell in cells:
                cert.vector(cell)
                require(max(map(abs, cell)) <= 1_000_000, "coordinate budget")
            board = frozenset(map(tuple, cells))
            require(len(board) == len(cells), "duplicate black cell")
            require(board not in seen, "duplicate starting board")
            seen.add(board)
        except ValueError as error:
            raise ValueError(f"start {number}: {error}") from error
    return rows


def reset(before, after, departures, shift):
    """Binary forward-rays-v1. Index the first departure on each orbit of +shift."""
    dx, dy = shift
    require(dx or dy, "zero shift")

    def split(x, y):
        # Adding the full signed shift increments q by one and preserves the
        # remainder, including distinct residue classes for nonprimitive shifts.
        q = x // dx if dx else y // dy
        return (x - q * dx, y - q * dy), q

    first = {}
    for cell in departures:
        key, q = split(*cell)
        first[key] = min(q, first.get(key, q))
    # For RL, mismatches are exactly the symmetric difference of these supports.
    for cell in before ^ {(x - dx, y - dy) for x, y in after}:
        key, q = split(*cell)
        if key in first and q >= first[key]:
            return False
    return True


def check(row):
    """Replay the full prefix once. Keep observations T-1 through T+104 only."""
    black = set(map(tuple, row["black"]))
    anchor = row["steps"]
    trace = []
    x = y = heading = 0
    for t in range(anchor + PERIOD + 1):
        cell = x, y
        dark = cell in black
        if t >= anchor - 1:
            trace.append((x, y, heading, int(dark)))
            if t == anchor:
                before = black.copy()
            if t == anchor + PERIOD:
                break
        if dark:
            black.remove(cell)
            heading = (heading - 1) % 4
        else:
            black.add(cell)
            if len(black) > MAX_BLACK:
                raise ValueError("live black cell budget")
            heading = (heading + 1) % 4
        dx, dy = cert.DIRECTIONS[heading]
        x, y = x + dx, y + dy

    start, end = trace[1], trace[-1]
    shift = [end[0] - start[0], end[1] - start[1]]
    require(any(shift) and cert.agrees(start, end, shift, 3), "no translated anchor pose")
    sites = {obs[:2] for obs in trace[1:-1]}
    require(reset(before, black, sites, shift), "forward-ray reset failed, onset unresolved")
    pair = [trace[0], trace[-2]]
    require(not cert.agrees(*pair, shift, 4), "observation already translates at steps - 1")
    return shift, pair


def encode(obj):
    return (json.dumps(obj, separators=(",", ":")) + "\n").encode()


def write_batch(directory, rows, digest):
    cases = directory / "cases"
    cases.mkdir()
    provenance = {"sha256": digest, "starts": []}
    if digest == SHA256:
        provenance["url"] = SOURCE
    manifest = {}
    reports = []
    for number, row in rows:
        try:
            shift, pair = check(row)
        except ValueError as error:
            raise ValueError(f"start {number}: {error}") from error
        a = row["steps"]
        entry = dict(record=number, original=row)
        for label, t in (("onset", a), ("previous", a - 1)):
            name = f"{number:03d}-{label}.json"
            entry[label] = name
            claim = dict(kind="translates", observable="observation", period=PERIOD, shift=shift, T=t)
            evidence = dict(kind="replay-from-start", method="forward-rays-v1", anchor=a)
            raw = encode(dict(profile=cert.PROFILE, word="RL", ant=[0, 0], heading=0,
                              paint=sorted([x, y, 1] for x, y in row["black"]),
                              claim=claim, evidence=evidence))
            cert.parse(raw)
            (cases / name).write_bytes(raw)
            expected = dict(sha256=hashlib.sha256(raw).hexdigest(), method=evidence["method"], anchor=a)
            replayed = [0, a + PERIOD]
            if t == a:
                expected.update(result="verified-infinite", replayed=replayed)
            else:
                expected.update(result="counterexample", t=t, pair=pair)
            manifest[name] = expected
            report = dict(expected, checker="turmite-lean-interop/import_busy.py", version="0.1")
            report["replayed"] = replayed
            reports.append(encode(report))
        provenance["starts"].append(entry)
    for name, obj in (("manifest.json", manifest), ("provenance.json", provenance)):
        (directory / name).write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
    (directory / "reports.jsonl").write_bytes(b"".join(reports))


def import_busy(path, output, digest=SHA256, record=None):
    require(not os.path.lexists(output), "output already exists")
    starts = read_starts(path, digest)
    if record is None:
        rows = list(enumerate(starts, 1))
    else:
        require(1 <= record <= len(starts), "record out of range")
        rows = [(record, starts[record - 1])]
    require(sum(row["steps"] + PERIOD for _, row in rows) <= MAX_TOTAL, "total replay budget")
    with TemporaryDirectory(dir=output.parent) as tmp:
        staging = Path(tmp) / "batch"
        staging.mkdir()
        write_batch(staging, rows, digest)
        require(not os.path.lexists(output), "output already exists")
        staging.rename(output)
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="local busy.json")
    parser.add_argument("output", type=Path, help="new directory in an existing parent")
    parser.add_argument("--record", type=int, help="check one start by its 1-based source index")
    parser.add_argument("--sha256", default=SHA256, help="expected file digest for another snapshot")
    args = parser.parse_args()
    try:
        count = import_busy(args.input, args.output, args.sha256, args.record)
    except (OSError, ValueError, OverflowError, RecursionError) as error:
        sys.exit(f"Busy-ant import failed: {error}")
    print(f"{count} starts checked, {count} verified onsets and {count} preceding counterexamples.")


if __name__ == "__main__":
    main()
