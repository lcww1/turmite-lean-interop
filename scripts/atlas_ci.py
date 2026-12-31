"""Cold producers and cumulative joins for the Atlas job in Verify.

Products are private to one workflow attempt. Never transport a .lake directory,
Lake configuration, executable, cache or script from one runner to another.
"""
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ATLAS = ROOT / "studies/atlas-cohort"
LAKE = ATLAS / ".lake"
BUILD = LAKE / "build"
INBOX = LAKE / "incoming"
OUTBOX = LAKE / "outgoing"

# Counts are generated files, including splits at exits, not nominal intervals.
BLOCKS = dict(Mega8=261, Mega16=521, Mega24=518, Mega32=516, Mega40=516,
              Mega48=516, Mega56=516, Mega64=514, Mega72=515, Mega80=514,
              Mega88=514, Mega100=618, PilotEight=453, PilotSixteen=513)
ROWS = dict(Short30=("Half", "Rigid"), Short16=("Pairs", "Rigid"),
            Short18=("Rigid",), Short19=("Rigid", "Choices"), Short350=(),
            Short508=(), Short700=("Profile",), ShortMillion=("Edge", "Witness"))
SIDE = ("Short62", "Short38", "Short26", "Short25", "WrapCases", "WrapLong",
        "GapWalk", "GapReturn60", "Sample128", "Sample154", "LRPowers", "GapReturn",
        "GapTypes")

# Each row runs after the previous join and adds the listed independent producers.
# Only new Atlas modules are forwarded. The original scripts still build their roots.
CHAIN = {
    "base": ((), ("Mega4", "Frontier3048.Verified")),
    "m8": (("Mega8",), ("Mega8", "Frontier3884.Verified")),
    "m16": (("Mega16",), ("Mega16", "Frontier6668.Verified")),
    "m24": (("Mega24",), ("Mega24", "Frontier12396.Verified")),
    "m32": (("Mega32",), ("Mega32", "Frontier24504.Verified")),
    "m40": (("Mega40",), ("Mega40", "Frontier35252.Verified")),
    "m56": (("Mega48", "Mega56"), ("Control48", "Control56")),
    "m72": (("Mega64", "Mega72"), ("Control64", "Control72")),
    "m88": (("Mega80", "Mega88"), ("Control80", "Control88")),
    "m100": (("Mega100",), ("Mega100", "Control100")),
    "schedule": (("PilotEight", "PilotSixteen"), ("ScheduleSixteen", "LastFailure.Vanishing")),
    "ledger": (("side", *ROWS), ()),
}


def inputs(part):
    if part == "bench":
        return ["base"]
    if part == "frontier":
        return [*inputs("m40"), "m40"]
    names = []
    for stage, (additional, _) in CHAIN.items():
        names.extend(additional)
        if stage == part:
            return names
        names.append(stage)
    raise ValueError(part)


def targets(part):
    if part in BLOCKS:
        paths = sorted((ATLAS / part).glob("Block*.lean"))
        if (len(paths) != BLOCKS[part] or
                any(not re.fullmatch(r"Block[0-9]+", p.stem) or p.is_symlink() for p in paths)):
            raise ValueError(f"Unexpected block inventory for {part}")
        return tuple(f"{part}.{p.stem}" for p in paths)
    if part in ROWS:
        return tuple(f"{part}.{name}" for name in ("Rows", *ROWS[part]))
    if part == "side":
        return ("Short62", "Short38", "Sample128", "Sample154")
    return CHAIN[part][1]


def build(part):
    if part not in (*BLOCKS, *ROWS, "side"):
        raise ValueError(part)
    names = targets(part)
    print(f"{part}: lake build {len(names)} explicit targets, {names[0]} … {names[-1]}", flush=True)
    subprocess.run(["lake", "--no-cache", "build", *names], cwd=ATLAS, check=True)


def identity():
    def read(*args):
        return subprocess.check_output(args, cwd=ATLAS, text=True).strip()

    key = {name: os.environ[name] for name in (
        "GITHUB_SHA", "GITHUB_REPOSITORY", "GITHUB_EVENT_NAME", "GITHUB_RUN_ID",
        "GITHUB_RUN_ATTEMPT", "RUNNER_OS", "RUNNER_ARCH")}
    if read("git", "rev-parse", "HEAD") != key["GITHUB_SHA"]:
        raise ValueError("Wrong checkout")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=ROOT, check=True)
    return dict(key, tree=read("git", "rev-parse", "HEAD^{tree}"),
                lean=read("lean", "--version"), lake=read("lake", "--version"))


def label(name):
    return "atlas-" + os.environ["GITHUB_RUN_ATTEMPT"] + "-" + name


def plan(part):
    names = list(map(label, inputs(part)))
    pattern = names[0] if len(names) == 1 else "{" + ",".join(names) + "}"
    with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
        print("pattern=" + pattern, file=stream)


# This project's ordinary Lean modules produce all seven files on 4.37.1.
# Lake regenerates transient setup files. Never restore a partial module.
SUFFIXES = {"lib/lean": ("olean", "olean.hash", "ilean", "ilean.hash", "trace"),
            "ir": ("c", "c.hash")}


def products(module):
    if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", module):
        raise ValueError(module)
    stem = module.replace(".", "/")
    if not (ATLAS / (stem + ".lean")).is_file():
        raise ValueError(f"No source for {module}")
    for folder, suffixes in SUFFIXES.items():
        for suffix in suffixes:
            yield f"{folder}/{stem}.{suffix}"


def validate(part, modules):
    required = set(targets(part))
    if not required <= modules:
        raise ValueError(f"Missing {part} modules: {sorted(required - modules)[:3]}")
    if part in BLOCKS and modules != required:
        raise ValueError(f"Non-block product for {part}")
    if part in ROWS or part == "side":
        allowed = SIDE if part == "side" else (part,)
        if any(m.split(".")[0] not in allowed for m in modules):
            raise ValueError(f"Wrong namespace for {part}")


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def safe_files(root):
    if root.is_symlink() or not root.is_dir():
        raise ValueError(root)
    for p in root.rglob("*"):
        if p.is_symlink() or not (p.is_file() or p.is_dir()):
            raise ValueError(p)
        if p.is_file():
            yield str(p.relative_to(root))


def publish(part, key):
    names = {p[:-6].replace("/", ".") for p in safe_files(BUILD / "lib/lean")
             if p.endswith(".olean")}
    if part in BLOCKS:
        names.intersection_update(targets(part))
    elif part in ROWS or part == "side":
        allowed = SIDE if part == "side" else (part,)
        names = {n for n in names if n.split(".")[0] in allowed}
    elif part != "base":
        names.difference_update(json.loads((LAKE / "inherited.json").read_text()))
    validate(part, names)
    OUTBOX.mkdir()
    hashes = {}
    for name in sorted(names):
        for rel in products(name):
            src = BUILD / rel
            dest = OUTBOX / rel
            if src.is_symlink() or not src.is_file():
                raise ValueError(src)
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(src, dest)
            hashes[rel] = sha(dest)
    manifest = dict(key=key, part=part, modules=sorted(names), files=hashes)
    (OUTBOX / "manifest.json").write_text(json.dumps(manifest, sort_keys=True))
    print(f"{part}: sealed {len(names)} modules, {len(hashes)} files")


def restore(part, key):
    expected = {label(name): name for name in inputs(part)}
    # download-artifact v8 flattens exactly one match even with merge-multiple false.
    flat = len(expected) == 1 and (INBOX / "manifest.json").is_file()
    if INBOX.is_symlink() or not INBOX.is_dir():
        raise ValueError("Missing Atlas inbox")
    if not flat and {p.name for p in INBOX.iterdir()} != set(expected):
        raise ValueError("Missing or unexpected Atlas artifacts")
    seen = set()
    moves = []
    for folder, owner in expected.items():
        root = INBOX if flat else INBOX / folder
        found = set(safe_files(root))
        found.remove("manifest.json")
        data = json.loads((root / "manifest.json").read_text())
        if data["key"] != key or data["part"] != owner:
            raise ValueError(f"Wrong provenance for {owner}")
        names = set(data["modules"])
        if seen & names or len(names) != len(data["modules"]):
            raise ValueError(f"Duplicate module at {owner}")
        validate(owner, names)
        seen.update(names)
        if found != set(data["files"]) or found != {p for m in names for p in products(m)}:
            raise ValueError(f"Incomplete or unexpected files for {owner}")
        for rel in sorted(found):
            if sha(root / rel) != data["files"][rel]:
                raise ValueError(f"Digest mismatch: {rel}")
            moves.append((root / rel, BUILD / rel))
    # Validate the entire input before installing anything. Same filesystem, no second copy.
    BUILD.mkdir()
    for src, dest in moves:
        dest.parent.mkdir(parents=True, exist_ok=True)
        src.rename(dest)
    (LAKE / "inherited.json").write_text(json.dumps(sorted(seen)))
    print(f"{part}: restored {len(seen)} modules from {len(expected)} verified artifacts")
    print("Free scratch bytes:", shutil.disk_usage(LAKE).free)


if __name__ == "__main__":
    action, part = sys.argv[1:]
    if action == "plan":
        plan(part)
    elif action == "build":
        build(part)
    else:
        {"publish": publish, "restore": restore}[action](part, identity())
