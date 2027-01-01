"""Small reference reader for docs/CertificateProfile.md (standard library only)."""
import argparse
import hashlib
import json
from itertools import product
from pathlib import Path

PROFILE = "literal-square-draft-2"
OBSERVABLES = {"position": 2, "pose": 3, "observation": 4}
DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))
LLRR = {
    "kind": "theorem-instance",
    "premise": "blank-left-aligned-equal-pairs",
    "repo": "lcww1/turmite-lean",
    "commit": "748bb014b8eb3cdbd3dcae10b881fa91584897d8",
    "path": "TurmiteLean/Highways/PairedReturns.lean",
    "theorem": "TurmiteLean.Highways.PairAligned.no_translated_tail",
    "toolchain": "leanprover/lean4:v4.34.1",
    "statement": "theorem llrr_excluded : ¬ TranslatedTail (fun t => (orbit llrr t).cell)",
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique_object(items):
    obj = {}
    for key, value in items:
        require(key not in obj, "duplicate key")
        obj[key] = value
    return obj


def reject_number(token):
    raise ValueError("expected integer token")


def fields(obj, keys):
    require(isinstance(obj, dict) and obj.keys() == set(keys), "unexpected or missing fields")


def vector(value, size=2):
    require(isinstance(value, list) and len(value) == size and
            all(type(i) is int for i in value), "expected integer vector")


def integer(token):
    if len(token.lstrip("-")) > 640:
        raise OverflowError("integer budget")
    return int(token)


def parse(data, step=False):
    doc = json.loads(data.decode("utf-8"), object_pairs_hook=unique_object,
                     parse_int=integer, parse_float=reject_number, parse_constant=reject_number)
    keys = ["profile", "word", "ant", "heading", "paint"]
    fields(doc, keys if step else keys + ["claim", "evidence"])
    require(doc["profile"] == PROFILE, "wrong profile")
    w = doc["word"]
    require(isinstance(w, str) and w and set(w) <= set("LR"), "word")
    vector(doc["ant"])
    require(type(doc["heading"]) is int and 0 <= doc["heading"] < 4, "heading")
    require(isinstance(doc["paint"], list), "paint")
    previous = None
    for mark in doc["paint"]:
        vector(mark, 3)
        require(previous is None or previous < mark[:2], "paint order or duplicate")
        require(0 < mark[2] < len(w), "paint index")
        previous = mark[:2]
    if step:
        return doc

    c, e = doc["claim"], doc["evidence"]
    require(isinstance(c, dict) and isinstance(e, dict), "expected objects")
    if c.get("kind") == "no-nonzero-translated-position-tail":
        fields(c, ["kind"])
        fields(e, LLRR)
        require(e["kind"] == "theorem-instance" and
                all(isinstance(e[k], str) for k in e if k != "allowed_axioms") and
                isinstance(e["allowed_axioms"], list) and
                all(isinstance(a, str) for a in e["allowed_axioms"]), "theorem metadata")
    else:
        fields(c, ["kind", "observable", "period", "shift", "T"])
        require(c["kind"] == "translates" and isinstance(c["observable"], str)
                and c["observable"] in OBSERVABLES, "claim or observable")
        vector(c["shift"])
        require(any(c["shift"]), "zero shift")
        require(type(c["period"]) is int and c["period"] > 0, "period")
        require(type(c["T"]) is int and c["T"] >= 0, "T")
        fields(e, ["kind", "method", "anchor"] if "anchor" in e else ["kind", "method"])
        require(e["kind"] == "replay-from-start" and
                e["method"] in ("forward-rays-v1", "tight-rectangle-v1"), "method")
        a = e.get("anchor", c["T"])
        require(type(a) is int and a >= c["T"], "anchor")
    return doc


def replay(doc, end, anchor):
    """Return pre-write observations 0..end and the two sparse boundary boards."""
    w, h = doc["word"], doc["heading"]
    x, y = doc["ant"]
    board = {(i, j): phase for i, j, phase in doc["paint"]}
    trace = []
    for t in range(end + 1):
        if t == anchor:
            before = board.copy()
        phase = board.get((x, y), 0)
        trace.append((x, y, h, phase))
        if t == end:
            break
        h = (h + (1 if w[phase] == "R" else -1)) % 4
        if phase + 1 == len(w):
            board.pop((x, y), None)
        else:
            board[x, y] = phase + 1
        dx, dy = DIRECTIONS[h]
        x, y = x + dx, y + dy
    return trace, before, board


def agrees(left, right, v, width):
    x, y = left[:2]
    return (x + v[0], y + v[1]) + left[2:width] == right[:width]


def on_ray(z, b, v):
    axis = 0 if v[0] else 1
    k, rem = divmod(z[axis] - b[axis], v[axis])
    other = 1 - axis
    return rem == 0 and k >= 0 and z[other] == b[other] + k * v[other]


def reset(before, after, sites, v):
    dx, dy = v
    candidates = set(before) | {(x - dx, y - dy) for x, y in after}
    for x, y in candidates:
        if before.get((x, y), 0) != after.get((x + dx, y + dy), 0):
            if any(on_ray((x, y), b, v) for b in sites):
                return False
    return True


def translation(doc):
    c, e = doc["claim"], doc["evidence"]
    t0, p, v = c["T"], c["period"], c["shift"]
    a = e.get("anchor", t0)
    width = OBSERVABLES[c["observable"]]
    info = {"method": e["method"], "anchor": a}
    if a + 2*p > 100_000:
        return dict(info, result="evidence-not-verified", reason="replay budget")
    trace, before, after = replay(doc, a + p, a)
    info["replayed"] = [0, a + p]
    sites = {row[:2] for row in trace[a:a+p]}
    if e["method"] == "tight-rectangle-v1":
        xs, ys = zip(*sites)
        cols = range(min(xs), max(xs)+1)
        rows = range(min(ys), max(ys)+1)
        size = len(cols) * len(rows)
        sites = product(cols, rows)
    else:
        size = len(sites)
    if size * (1 + len(before) + len(after)) > 2_000_000:
        return dict(info, result="evidence-not-verified", reason="support budget")
    pose = agrees(trace[a], trace[a+p], v, 3)
    passed = pose and reset(before, after, list(sites), v)
    # If the sufficient test fails, look for an actual counterexample for one
    # full block. A failed reset on an unread site says nothing by itself.
    stop = a if passed else a + p
    if not passed:
        trace, _, _ = replay(doc, stop + p - 1, a)
        info["replayed"] = [0, stop + p - 1]
    for t in range(t0, stop):
        if not agrees(trace[t], trace[t+p], v, width):
            return dict(info, result="counterexample", t=t, pair=[trace[t], trace[t+p]])
    if not passed:
        return dict(info, result="evidence-not-verified", reason="reset failed" if pose else "pose failed")
    return dict(info, result="verified-infinite")


def report(data, step=False):
    info = {"sha256": hashlib.sha256(data).hexdigest(),
            "checker": "turmite-lean-interop/certificate.py", "version": "0.1"}
    try:
        doc = parse(data, step)
    except (OverflowError, RecursionError):
        return dict(info, result="evidence-not-verified", reason="reader budget")
    except ValueError as error:
        return dict(info, result="invalid-input", reason=str(error))
    if step:
        trace, _, board = replay(doc, 1, 0)
        return dict(info, result="finite-only", method="step", replayed=[0, 1],
                    read=trace[0][3], next_pose=trace[1][:3], next_read=trace[1][3],
                    written=board.get(trace[0][:2], 0))
    if doc["evidence"]["kind"] == "theorem-instance":
        info.update(method="theorem-instance", kernel="not-run")
        if doc["evidence"] != LLRR:
            return dict(info, result="evidence-not-verified", reason="unmatched theorem pin")
        if (doc["word"], doc["ant"], doc["heading"], doc["paint"]) != ("LLRR", [0, 0], 0, []):
            return dict(info, result="evidence-not-verified", reason="unmatched start")
        return dict(info, result="hypotheses-match", matched=["blank-origin-north", "LLRR",
                                                            LLRR["premise"]])
    return dict(info, **translation(doc))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--step", action="store_true", help="read start-only probes")
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    for path in args.files:
        print(json.dumps(report(path.read_bytes(), args.step)))
