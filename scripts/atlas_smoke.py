"""Disposable branch only. Exercise the unchanged Atlas transfer implementation."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import atlas_ci as ci

BASE = ("Continue.Bridge", "PilotEight.Frames")
DELTA = ("PilotSixteen.Frames",)
# Only the target list changes. The inbox, provenance, validation, delta and
# publication paths are the same functions used in the Atlas proposal.
ci.CHAIN = {"base": ((), BASE), "delta": ((), DELTA), "join": ((), ())}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def gate(results):
    print("Gate inputs:", results, flush=True)
    if results != ["success"] * 2:
        raise SystemExit("Incomplete Atlas verification")


def compare_and_gate():
    # Exercise the exact final ledger comparator without generating a ledger.
    for plan, expected in (("1300000", 0), ("1000000", 1)):
        with (ci.ATLAS / f"next-{plan}.csv").open("rb") as data:
            status = subprocess.run(["cmp", "-", "studies/atlas-cohort/next-1300000.csv"],
                                    cwd=ci.ROOT, stdin=data).returncode
        print(f"next-{plan} comparison exit {status}", flush=True)
        require(status == expected, "Comparator did not distinguish fixtures")
        child = subprocess.run([sys.executable, "-B", __file__, "gate"], env=dict(
            os.environ, RESULTS=json.dumps(["success", "failure" if status else "success"])))
        require(child.returncode == expected, "Comparison outcome did not reach gate")
        print(f"Fixture gate exit {child.returncode}", flush=True)
    for results in (["success", "skipped"], ["cancelled", "success"], ["success"]):
        try:
            gate(results)
        except SystemExit:
            continue
        raise RuntimeError("Gate accepted incomplete results")


def check_corrupt_copies(key):
    # Only mutate private copies. Require failure before any output is installed.
    for fault, reason in (("absent", "Missing or unexpected Atlas artifacts"),
                          ("wrong-commit", "Wrong provenance"),
                          ("wrong-attempt", "Wrong provenance"),
                          ("missing-file", "Incomplete or unexpected files"),
                          ("changed-file", "Digest mismatch")):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inbox = root / "in"
            shutil.copytree(ci.INBOX, inbox)
            delta = inbox / ci.label("delta")
            target = delta / "lib/lean/PilotSixteen/Frames.olean"
            if fault == "absent":
                delta.rename(root / "aside")
            elif fault.startswith("wrong-"):
                manifest = delta / "manifest.json"
                data = json.loads(manifest.read_text())
                field = "GITHUB_SHA" if fault == "wrong-commit" else "GITHUB_RUN_ATTEMPT"
                data["key"][field] += "-stale"
                manifest.write_text(json.dumps(data))
            elif fault == "missing-file":
                target.unlink()
            else:
                with target.open("ab") as f:
                    f.write(b"changed")
            with patch.multiple(ci, INBOX=inbox, LAKE=root, BUILD=root / "build"):
                try:
                    ci.restore("join", key)
                except ValueError as e:
                    require(str(e).startswith(reason), str(e))
                    require(not ci.BUILD.exists(), "Partial install")
                    print(f"Rejected {fault}: {e}", flush=True)
                else:
                    raise RuntimeError("Accepted " + fault)


def build(part):
    key = ci.identity()
    print(key, flush=True)
    require(not ci.BUILD.exists(), "Runner already has Atlas products")
    inherited = ()
    if part != "base":
        print("Download layout:", sorted(p.name for p in ci.INBOX.iterdir()), flush=True)
        if part == "join":
            check_corrupt_copies(key)
            compare_and_gate()
        ci.restore(part, key)
        inherited = BASE if part == "delta" else BASE + DELTA
        require(set(json.loads((ci.LAKE / "inherited.json").read_text())) == set(inherited),
                "Wrong inherited module set")

    def snapshot():
        result = {}
        for module in inherited:
            p = ci.BUILD / "lib/lean" / (module.replace(".", "/") + ".olean")
            result[module] = (p.stat().st_ino, p.stat().st_mtime_ns, ci.sha(p))
        return result

    before = snapshot()
    targets = BASE if part == "base" else BASE + DELTA
    cmd = ["/usr/bin/time", "-v", "lake", "--no-cache", "build", *targets]
    print("+", *cmd, flush=True)
    run = subprocess.run(cmd, cwd=ci.ATLAS, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    print(run.stdout, flush=True)
    run.check_returncode()
    require(before == snapshot(), "Lake rewrote an inherited olean")
    for name in inherited:
        require("Built " + name not in run.stdout, "Unexpected rebuild of " + name)
    print("Verified unchanged inherited oleans:", list(inherited), flush=True)
    subprocess.run(["du", "-sk", ".lake/build"], cwd=ci.ATLAS, check=True)
    if part == "join":
        subprocess.run(["lake", "env", "leanchecker", "--verbose", *targets],
                       cwd=ci.ATLAS, check=True)
    else:
        require(key == ci.identity(), "Checkout identity changed")
        ci.publish(part, key)
        data = json.loads((ci.OUTBOX / "manifest.json").read_text())
        require(set(data["modules"]) == set(ci.targets(part)), "Overlapping or incomplete output")
        print("Published modules:", data["modules"], flush=True)


if __name__ == "__main__":
    action = sys.argv[1]
    if action == "gate":
        gate(json.loads(os.environ["RESULTS"]))
    elif action == "plan":
        ci.plan(os.environ["PART"])
    elif action == "build" and os.environ["PART"] in ci.CHAIN:
        build(os.environ["PART"])
    else:
        raise SystemExit("Unknown smoke step")
