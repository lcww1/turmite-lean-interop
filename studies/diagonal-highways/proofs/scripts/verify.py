"""Check sources, the public Interop pin, proof dependencies, axioms and kernel replay."""
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "TurmiteLeanInterop"
URL = "https://github.com/lcww1/turmite-lean-interop.git"
REV = "27665fe58a1cd49eb1028ecab27c78dd52feb853"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, capture=False, cwd=ROOT):
    env = os.environ.copy()
    for key in ["ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(key, None)
    return subprocess.run(cmd, check=True, text=True, env=env, cwd=cwd,
                          stdout=subprocess.PIPE if capture else None).stdout


def original_bytes(path):
    """Undo the module header and visibility edits documented in SOURCES.md."""
    content = (ROOT / path).read_bytes()
    header, sep, body = content.partition(b"@[expose] public section\n")
    if not sep or not re.fullmatch(rb"module\n\n(?:public import [^\n]+\n)*", header):
        raise ValueError("Unexpected module header: " + path)
    if path == "Upstream/TurmiteLean/Highways/PrefixCertificate.lean":
        # Checked exposes resetOnRays and footprint in the public signature.
        body, count = re.subn(
            rb"^(def (?:unshift|onRay|onRays|footprint|support|resetOnRays) |"
            rb"instance \((?:d b c|drift|d) : Cell\))",
            rb"private \1", body, flags=re.M)
        if count != 9:
            raise ValueError("Unexpected visibility edits: " + path)
    return header.removeprefix(b"module\n\n").replace(b"public import ", b"import ") + body


def check_sources(online):
    with (ROOT / "sources.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    files = set((ROOT / "Upstream").rglob("*.lean"))
    if len(rows) != 37 or {ROOT / r["file"] for r in rows} != files:
        raise ValueError("Upstream file set changed")
    for row in rows:
        content = original_bytes(row["file"])
        if sha256(content).hexdigest() != row["sha256"]:
            raise ValueError("Modified upstream file: " + row["file"])
        if online:
            url = "https://raw.githubusercontent.com/lcww1/turmite-lean/{revision}/{source}"
            remote = subprocess.check_output([
                "curl", "--disable", "--fail", "--silent", "--show-error",
                "--connect-timeout", "10", "--max-time", "45", "--retry", "2",
                url.format(**row)])
            if remote != content:
                raise ValueError("Remote content differs: " + row["file"])
    for file in [*files, *ROOT.glob("*.lean"), *(ROOT / "PowerTransfer").glob("*.lean")]:
        if re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", file.read_text()):
            raise ValueError("Check source: " + file.name)
    print(f"Verified {len(files)} pinned sources.", flush=True)


def check_pin():
    package, = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if (package["name"], package["url"], package["inputRev"], package["rev"]) != (
            PACKAGE, URL, "v0.1.0", REV):
        raise ValueError("Unexpected Interop dependency")
    src = ROOT / ".lake" / "packages" / PACKAGE
    if run("git", "rev-parse", "HEAD", cwd=src, capture=True).strip() != REV:
        raise ValueError("Unexpected dependency checkout")
    if run("git", "status", "--porcelain", cwd=src, capture=True).strip():
        raise ValueError("Dependency checkout has local edits")
    print("Verified TurmiteLean Interop v0.1.0 at", REV, flush=True)


def audit():
    report = run("lake", "env", "lean", "Audit.lean", capture=True)
    if report.splitlines() != (ROOT / "evidence/audit.txt").read_text().splitlines():
        print(report)
        raise ValueError("Audit differs from the recorded proof dependency or axiom report")
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", report, re.M)
    edges = report.count(" uses ")
    if len(rows) != 19 or edges != 22:
        raise ValueError("Incomplete proof audit")
    for name, names in rows:
        if set(names.split(", ")) - ALLOWED:
            raise ValueError("Unexpected axiom for " + name)
    print(f"Verified {edges} proof dependencies and {len(rows)} axiom reports.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="replay the full import closure of Examples")
    parser.add_argument("--online", action="store_true", help="compare reconstructed upstream sources to GitHub")
    args = parser.parse_args()
    check_sources(args.online)
    run("lake", "build")
    check_pin()
    audit()
    if args.fresh:
        run("lake", "env", "leanchecker", "--verbose", "--fresh", "Examples")
    else:
        for mod in ["PowerTransfer", "Examples"]:
            run("lake", "env", "leanchecker", "--verbose", mod)
    print("All checks passed.")
