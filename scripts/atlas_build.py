"""Pass Lake build products between adjacent jobs of one Research run."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile

# The two path dependencies and the Atlas package itself. Never transfer
# source, .git, toolchains, package checkouts or Lake's executable config.
BUILDS = tuple(Path(package) / ".lake/build" for package in (
    ".", "studies/diagonal-highways/proofs", "studies/atlas-cohort",
))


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
    metadata = identity(os.environ["GITHUB_JOB"])
    # A retried producer gets a distinct artifact even at the same revision.
    metadata["attempt"] = os.environ["GITHUB_RUN_ATTEMPT"]
    with ZipFile(path, "x", compression=ZIP_DEFLATED, compresslevel=1) as archive:
        archive.writestr("build.json", json.dumps(metadata, sort_keys=True))
        for root in BUILDS:
            if root.resolve() != root.absolute() or not any((root / "lib/lean").rglob("*.olean")):
                raise ValueError(f"missing or linked build root {root}")
            for file in sorted(root.rglob("*")):
                if file.is_symlink():
                    raise ValueError(f"unexpected symlink {file}")
                if file.is_file():
                    archive.write(file, file.as_posix())
    return checksum(path)


def restore(path, producer, digest):
    if not digest or checksum(path) != digest:
        raise ValueError("missing or incorrect build SHA-256")
    for root in BUILDS:
        if root.exists() or root.resolve() != root.absolute():
            raise ValueError(f"expected a clean build directory at {root}")
    with ZipFile(path) as archive:
        metadata = json.loads(archive.read("build.json"))
        # A failed-job retry may legitimately reuse an earlier successful
        # attempt of the producer. The run ID and producer digest must match.
        metadata.pop("attempt")
        if metadata != identity(producer):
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
            file.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(entry) as src, file.open("xb") as dst:
                shutil.copyfileobj(src, dst)
        if not all(any((root / "lib/lean").rglob("*.olean")) for root in BUILDS):
            raise ValueError("incomplete build")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["pack", "restore"])
    args = parser.parse_args()
    path = Path(os.environ["RUNNER_TEMP"]) / "lake.zip"
    if args.operation == "pack":
        digest = pack(path)
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print(f"digest={digest}", file=output)
    else:
        digest = os.environ["BUILD_SHA256"]
        restore(path, os.environ["BUILD_FROM"], digest)
        path.unlink()
    print(f"{args.operation} {digest}")


if __name__ == "__main__":
    main()
