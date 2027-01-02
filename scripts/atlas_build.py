"""Pass cumulative and independently prepared Lake builds within one Research run."""
import argparse
from contextlib import ExitStack
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile

# The two path dependencies and the Atlas package itself. Never transfer
# source, .git, toolchains, package checkouts or Lake's executable config.
BUILDS = tuple(Path(package) / ".lake/build" for package in (
    ".", "studies/diagonal-highways/proofs", "studies/atlas-cohort",
))


ATLAS = Path("studies/atlas-cohort")

# Only the cumulative parent owns the shared dependencies. Preparation jobs
# contribute new Atlas modules, never a second copy of a shared build tree.
JOINS = {
    "short19-base": ("short16-base", "prepare-short19"),
    "short19": ("short19-base", "prepare-rigid19"),
    "short350": ("short19-base", "prepare-short350"),
    "short508": ("short350", "prepare-short700"),
    "gain32": ("gain", "prepare-gain32"),
    "gain48": ("gain32", "prepare-gain48"),
}
SHORT = {
    "prepare-short19": ("Short18.Rows", "Short19.Rows", "Short19.Choices"),
    "prepare-rigid19": ("Short19.Rigid",),
    "prepare-short350": ("Short350.Rows", "Gap328"),
    "prepare-short700": ("Short508.Rows", "Short700.Rows", "Short700.Profile"),
}
BLOCKS = {
    "prepare-gain32": (("GainTwentyFour", 516), ("GainThirtyTwo", 514)),
    "prepare-gain48": (("GainForty", 524), ("GainFortyEight", 556)),
}


def targets(producer):
    """Resolve the same preparation targets on both runners."""
    if producer in SHORT:
        return list(SHORT[producer])
    result = []
    for namespace, count in BLOCKS[producer]:
        blocks = sorted(p.stem for p in (ATLAS / namespace).glob("Block*.lean")
                        if re.fullmatch(r"Block[0-9]+", p.stem))
        if len(blocks) != count:
            raise ValueError(f"expected {count} blocks for {namespace}, got {len(blocks)}")
        result.extend(f"{namespace}.{block}" for block in blocks)
    if producer == "prepare-gain48":
        result.append("GainFortyEight.Stages")
    return result


def owned(producer, file):
    for directory in ("lib/lean", "ir"):
        root = BUILDS[-1] / directory
        if root in file.parents:
            path = file.relative_to(root)
            module = ".".join((*path.parts[:-1], path.name.split(".")[0]))
            if producer in BLOCKS:
                return any(module.startswith(n + ".") for n, _ in BLOCKS[producer])
            # Short19.VisitPhases and Short350.Pieces are used again later.
            # Only the earliest stage that needs each one supplies its files.
            rigid = (module.startswith("Short19.Prefix.") or
                     module in ("Short19.Rigid", "Short19.LLRRLRRLRLRLR"))
            if producer == "prepare-rigid19":
                return rigid
            if producer == "prepare-short19":
                return module.startswith(("Short18.", "Short19.")) and not rigid
            if producer == "prepare-short350":
                return (module.startswith(("Short350.", "Gap328.", "Walk328.")) or
                        module in ("Gap328", "Bridge172.Separation", "LastFailure.Automatic"))
            if producer == "prepare-short700":
                return (module.startswith(("Short508.", "Short700.")) or
                        module == "Frontier6668.Frequency")
    return False


def lake(roots, *, check):
    flags = ["--rehash", "--no-build"] if check else []
    subprocess.run(["lake", *flags, "build", *roots], cwd=ATLAS, check=True)


def identity(producer):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("checkout does not match the workflow revision")
    return dict(repo=os.environ["GITHUB_REPOSITORY"], run=os.environ["GITHUB_RUN_ID"],
                commit=head, producer=producer, os=os.environ["RUNNER_OS"],
                arch=os.environ["RUNNER_ARCH"], toolchain=Path("lean-toolchain").read_text().strip(),
                lean=subprocess.check_output(["lean", "--version"], text=True).strip())


def checksum(path):
    digest = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def pack(path):
    producer = os.environ["GITHUB_JOB"]
    metadata = identity(producer)
    prep = producer in BLOCKS or producer in SHORT
    if prep:
        metadata["targets"] = targets(producer)
    # A retried producer gets a distinct artifact even at the same revision.
    metadata["attempt"] = os.environ["GITHUB_RUN_ATTEMPT"]
    with ZipFile(path, "x", compression=ZIP_DEFLATED, compresslevel=1) as archive:
        archive.writestr("build.json", json.dumps(metadata, sort_keys=True))
        for root in (BUILDS[-1:] if prep else BUILDS):
            if root.resolve() != root.absolute() or not any((root / "lib/lean").rglob("*.olean")):
                raise ValueError(f"missing or linked build root {root}")
            for file in sorted(root.rglob("*")):
                if file.is_symlink():
                    raise ValueError(f"unexpected symlink {file}")
                if file.is_file() and (not prep or owned(producer, file)):
                    archive.write(file, file.as_posix())
    return checksum(path)


def restore(path, producer, digest, *, extra=None):
    """Preflight the complete union before creating a single build file."""
    for root in BUILDS:
        if root.exists() or root.resolve() != root.absolute():
            raise ValueError(f"expected a clean build directory at {root}")
    sources = [(path, producer, digest)]
    if extra is not None:
        if JOINS.get(os.environ["GITHUB_JOB"]) != (producer, extra[1]):
            raise ValueError("unexpected pair of build producers")
        sources.append(extra)
    with ExitStack() as stack:
        files = {}
        for index, (source, job, sha) in enumerate(sources):
            if not sha or checksum(source) != sha:
                raise ValueError("missing or incorrect build SHA-256")
            archive = stack.enter_context(ZipFile(source))
            metadata = json.loads(archive.read("build.json"))
            # A successful prerequisite may come from a previous attempt of this run.
            metadata.pop("attempt")
            expected = identity(job)
            if index:
                expected["targets"] = targets(job)
            if metadata != expected:
                raise ValueError("wrong build provenance")
            seen = set()
            for entry in archive.infolist():
                file = Path(entry.filename)
                if file in seen or ".." in file.parts or file.as_posix() != entry.filename:
                    raise ValueError(f"invalid build entry {file}")
                seen.add(file)
                if entry.filename == "build.json":
                    continue
                if not any(root in file.parents for root in BUILDS):
                    raise ValueError(f"outside build directories: {file}")
                if index and not owned(job, file):
                    raise ValueError(f"unowned build entry {file}")
                if file in files:
                    raise ValueError(f"overlapping build entry {file}")
                files[file] = (archive, entry)
            if index:
                for module in expected["targets"]:
                    obj = BUILDS[-1] / "lib/lean" / (module.replace(".", "/") + ".olean")
                    if obj not in seen:
                        raise ValueError(f"missing prepared module {module}")
            elif not all(any(root / "lib/lean" in f.parents and f.suffix == ".olean"
                             for f in seen) for root in BUILDS):
                raise ValueError("incomplete build")
        for file, (archive, entry) in files.items():
            file.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(entry) as src, file.open("xb") as dst:
                shutil.copyfileobj(src, dst)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["prepare", "pack", "restore", "join"])
    args = parser.parse_args()
    path = Path(os.environ["RUNNER_TEMP"]) / "lake.zip"
    if args.operation == "prepare":
        roots = targets(os.environ["GITHUB_JOB"])
        print(f"Preparing {len(roots)} targets for {os.environ['GITHUB_JOB']}")
        lake(roots, check=False)
        lake(roots, check=True)
        return
    if args.operation == "pack":
        digest = pack(path)
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print(f"digest={digest}", file=output)
    else:
        digest = os.environ["BUILD_SHA256"]
        if args.operation == "join":
            prepared = path.parent / "prepared" / "lake.zip"
            job = os.environ["PREP_FROM"]
            restore(path, os.environ["BUILD_FROM"], digest,
                    extra=(prepared, job, os.environ["PREP_SHA256"]))
            print(f"Joining {job} {os.environ['PREP_SHA256']} with {os.environ['BUILD_FROM']}")
            lake([os.environ["BUILD_TARGET"], *targets(job)], check=True)
            prepared.unlink()
        else:
            if os.environ["GITHUB_JOB"] in JOINS:
                raise ValueError("required preparation missing")
            restore(path, os.environ["BUILD_FROM"], digest)
        path.unlink()
    print(f"{args.operation} {digest}")


if __name__ == "__main__":
    main()
