"""Optional finite endpoint cross-check via the external Turmite Golly v1 bridge."""
import csv
from pathlib import Path
import shutil
import sys
import tempfile


def check(bridge_root, tmp):
    src = tmp / "src"
    src.mkdir()
    for name in ["bridge.py", "generate_rule.py", "rule_tree.py"]:
        shutil.copyfile(bridge_root / "src" / name, src / name)
    sys.path.insert(0, str(src))
    import bridge

    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["q", "mark_x", "mark_y", "time", "x", "y", "heading", "read", "x18", "y18",
                  "heading18", "read18", "trace_matches"])
    for q in [0, 1, 10, 100, 1000]:
        a, b = 2-q, -1-q
        seed = bridge.blank("LLRLLR")
        seed["cells"] = [[a, b, 3]]
        last = 55 + 18*q
        def sample(t):
            result, state = bridge.run_golly(seed, t, tmp / f"q{q}-t{t}")
            if result["status"] != "PASS" or state["step"] != t:
                raise RuntimeError(result)
            x, y, h, _ = state["head"]
            phase = {(i, j): c for i, j, c in state["cells"]}.get((x, y), 0)
            return x, y, h, phase
        for t in [last, last+1]:
            x, y, h, u = sample(t)
            X, Y, H, v = sample(t+18)
            if (X, Y, H) != (x-1, y-1, h) or (t == last and (x, y) != (a, b)):
                raise ValueError(f"Wrong pose for q={q}, t={t}")
            if (u == v) != (t > last):
                raise ValueError(f"Unexpected phase comparison for q={q}, t={t}")
            out.writerow([q, a, b, t, x, y, h, u, X, Y, H, v, u == v])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]), Path(tmp).resolve())
