"""Offline tests for the same-run Lake handoff. No Lean installation required."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

import atlas_build as build


class Handoff(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        before = Path.cwd()
        os.chdir(tmp.name)
        self.addCleanup(os.chdir, before)
        self.enter(patch.dict(os.environ, GITHUB_REPOSITORY="test/atlas", GITHUB_SHA="a" * 40,
                              GITHUB_RUN_ID="123", GITHUB_RUN_ATTEMPT="1", GITHUB_JOB="gain",
                              RUNNER_OS="Linux", RUNNER_ARCH="X64"))
        self.enter(patch.object(build.subprocess, "check_output",
                                side_effect=lambda cmd, **kw: "a" * 40 if cmd[0] == "git" else "Lean"))
        Path("lean-toolchain").write_text("leanprover/lean4:v4.37.1\n")
        self.path = Path("lake.zip")
        for root in build.BUILDS:
            lib = root / "lib/lean"
            lib.mkdir(parents=True)
            (lib / "Part.olean").write_bytes(bytes(range(256)))
            (lib / "Part.trace").write_text("trace\n")
            (root.parent / "config").write_text("not part of the build")
        self.digest = build.pack(self.path)
        for root in build.BUILDS:
            shutil.rmtree(root)

    def enter(self, context):
        context.start()
        self.addCleanup(context.stop)

    def test_same_run_retry(self):
        with patch.dict(os.environ, GITHUB_RUN_ATTEMPT="2", GITHUB_JOB="gain32"):
            build.restore(self.path, "gain", self.digest)
        with ZipFile(self.path) as archive:
            self.assertEqual(len(archive.namelist()), 1 + 2 * len(build.BUILDS))
        for root in build.BUILDS:
            self.assertEqual((root / "lib/lean/Part.olean").read_bytes(), bytes(range(256)))
            self.assertEqual((root / "lib/lean/Part.trace").read_text(), "trace\n")
        with self.assertRaisesRegex(ValueError, "clean build"):
            build.restore(self.path, "gain", self.digest)

    def test_wrong_source_or_platform(self):
        for key in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "RUNNER_OS", "RUNNER_ARCH"):
            with self.subTest(key=key), patch.dict(os.environ, {key: "wrong"}):
                with self.assertRaises(ValueError):
                    build.restore(self.path, "gain", self.digest)
        with self.assertRaisesRegex(ValueError, "provenance"):
            build.restore(self.path, "short19", self.digest)
        Path("lean-toolchain").write_text("different pin")
        with self.assertRaisesRegex(ValueError, "provenance"):
            build.restore(self.path, "gain", self.digest)
        self.assertFalse(any(root.exists() for root in build.BUILDS))

    def test_missing_or_changed(self):
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            build.restore(self.path, "gain", "")
        with self.path.open("ab") as stream:
            stream.write(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            build.restore(self.path, "gain", self.digest)
        self.path.unlink()
        with self.assertRaises(FileNotFoundError):
            build.restore(self.path, "gain", self.digest)
        with self.assertRaisesRegex(ValueError, "missing"):
            build.pack(self.path)

    def test_unsafe_entry(self):
        with ZipFile(self.path, "a") as archive:
            archive.writestr(".lake/build/../../outside", b"unexpected")
        with self.assertRaisesRegex(ValueError, "invalid build entry"):
            build.restore(self.path, "gain", build.checksum(self.path))
        self.assertFalse(Path("outside").exists())

    def test_symlink(self):
        build.restore(self.path, "gain", self.digest)
        (build.BUILDS[0] / "link").symlink_to(Path("lean-toolchain").absolute())
        with self.assertRaisesRegex(ValueError, "symlink"):
            build.pack(Path("other.zip"))

    def prepared(self):
        """A two-block fixture plus a dependency also built by the parent."""
        root = build.BUILDS[-1]
        (root / "lib/lean").mkdir(parents=True)
        (root / "lib/lean/Part.olean").write_bytes(b"must not replace parent")
        extra = Path("prepared.zip")
        for ns in ("GainTwentyFour","GainThirtyTwo"):
            src = build.ATLAS / ns
            src.mkdir()
            (src / "Block10.lean").write_text("")
            (src / "Shared.lean").write_text("")
            dest = root / "lib/lean" / ns
            dest.mkdir()
            (dest / "Block10.olean").write_bytes(ns.encode())
            (dest / "Block10.trace").write_text("trace")
        name = "prepare-gain32"
        self.enter(patch.dict(build.BLOCKS, {name: (("GainTwentyFour", 1), ("GainThirtyTwo", 1))}))
        self.enter(patch.dict(os.environ, GITHUB_JOB="gain32"))
        with patch.dict(os.environ, GITHUB_JOB=name):
            sha = build.pack(extra)
        shutil.rmtree(root)
        return extra, name, sha

    def test_disjoint_join(self):
        extra = self.prepared()
        with ZipFile(extra[0]) as z:
            self.assertFalse(any("Part.olean" in s for s in z.namelist()))
        build.restore(self.path, "gain", self.digest, extra=extra)
        root = build.BUILDS[-1] / "lib/lean"
        self.assertEqual((root / "Part.olean").read_bytes(), bytes(range(256)))
        self.assertEqual((root / "GainTwentyFour/Block10.olean").read_bytes(), b"GainTwentyFour")
        self.assertTrue((root / "GainThirtyTwo/Block10.trace").exists())

    def test_join_preflight(self):
        path, producer, sha = self.prepared()
        for job, digest, error in [(producer, "", "SHA-256"), (producer, self.digest, "SHA-256"),
                                   ("prepare-gain48", sha, "unexpected pair")]:
            with self.subTest(job=job, digest=digest), self.assertRaisesRegex(ValueError, error):
                build.restore(self.path, "gain", self.digest, extra=(path, job, digest))
        with self.assertRaises(FileNotFoundError):
            build.restore(self.path, "gain", self.digest, extra=(Path("lost.zip"), producer, sha))
        with ZipFile(path, "a") as z:
            z.writestr(str(build.BUILDS[0] / "lib/lean/Foreign.olean"), b"extra")
        with self.assertRaisesRegex(ValueError, "unowned"):
            build.restore(self.path, "gain", self.digest, extra=(path, producer, build.checksum(path)))
        self.assertFalse(any(root.exists() for root in build.BUILDS))

    def test_reject_overwrite(self):
        extra = self.prepared()
        with ZipFile(self.path, "a") as z:
            z.writestr(str(build.BUILDS[-1] / "lib/lean/GainThirtyTwo/Block10.olean"), b"old")
        with self.assertRaisesRegex(ValueError, "overlapping"):
            build.restore(self.path, "gain", build.checksum(self.path), extra=extra)
        self.assertFalse(any(root.exists() for root in build.BUILDS))

    def test_incomplete_roster(self):
        extra = self.prepared()
        (build.ATLAS / "GainTwentyFour/Block10.lean").unlink()
        with self.assertRaisesRegex(ValueError, "expected 1 blocks"):
            build.restore(self.path, "gain", self.digest, extra=extra)

    def test_prepared_metadata_and_omission(self):
        import json
        path, name, _ = self.prepared()
        for change in ("run", "producer", "targets", "missing"):
            bad = Path(change + ".zip")
            with ZipFile(path) as src, ZipFile(bad, "x") as dest:
                for member in src.namelist():
                    data = src.read(member)
                    if member == "build.json" and change != "missing":
                        data = json.dumps(dict(json.loads(data), **{change: "other"}))
                    if change == "missing" and member.endswith("Block10.olean"):
                        continue
                    dest.writestr(member, data)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "provenance|missing prepared"):
                build.restore(self.path, "gain", self.digest, extra=(bad, name, build.checksum(bad)))
            self.assertFalse(any(root.exists() for root in build.BUILDS))

    def test_short_ownership(self):
        # Later rows import these earlier modules. Only one job can supply them.
        for module, owner in [
                ("Short18.Rows", "prepare-short19"),
                ("Short19.VisitPhases", "prepare-short19"),
                ("Short19.Prefix.LLRRLRRLRLRLR.Block16384", "prepare-rigid19"),
                ("Short19.LLRRLRRLRLRLR", "prepare-rigid19"),
                ("Short19.Rigid", "prepare-rigid19"),
                ("Short350.Pieces", "prepare-short350"),
                ("LastFailure.Automatic", "prepare-short350"),
                ("Gap328", "prepare-short350"),
                ("Bridge172.Separation", "prepare-short350"),
                ("Walk328.Terminal", "prepare-short350"),
                ("Short508.Sections", "prepare-short700"),
                ("Frontier6668.Frequency", "prepare-short700"),
                ("Short700.Rows", "prepare-short700"),
                ("Short16.Emit", None)]:
            for folder, suffix in (("lib/lean", ".olean"), ("lib/lean", ".trace"),
                                   ("ir", ".c.hash"), ("ir", ".setup.json")):
                path = build.BUILDS[-1] / folder / (module.replace(".", "/") + suffix)
                producers = [j for j in build.SHORT if build.owned(j, path)]
                self.assertEqual(producers, [owner] if owner else [], path)

    def test_short_joins(self):
        # Exercise both branches from Short19 and the two later merges.
        for consumer, (parent, prep) in build.JOINS.items():
            if prep not in build.SHORT:
                continue
            with self.subTest(consumer=consumer):
                build.restore(self.path, "gain", self.digest)
                base = Path(parent + "-" + consumer + ".zip")
                with patch.dict(os.environ, GITHUB_JOB=parent):
                    sha = build.pack(base)
                dest = Path(consumer)
                dest.mkdir()
                base.rename(dest / "lake.zip")
                output = dest / "prepared/lake.zip"
                output.parent.mkdir()
                roots = build.targets(prep)
                for m in roots:
                    o = build.BUILDS[-1] / "lib/lean" / (m.replace(".", "/") + ".olean")
                    o.parent.mkdir(parents=True, exist_ok=True)
                    o.write_bytes(b"prepared")
                with patch.dict(os.environ, GITHUB_JOB=prep):
                    digest = build.pack(output)
                for root in build.BUILDS:
                    shutil.rmtree(root)
                with patch.dict(os.environ, GITHUB_JOB=consumer, RUNNER_TEMP=str(dest),
                                BUILD_FROM=parent, BUILD_SHA256=sha, BUILD_TARGET="Previous",
                                PREP_FROM=prep, PREP_SHA256=digest):
                    with patch("sys.argv", ["atlas_build.py", "restore"]):
                        with self.assertRaisesRegex(ValueError, "preparation missing"):
                            build.main()
                    with patch("sys.argv", ["atlas_build.py", "join"]), \
                            patch.object(build.subprocess, "run") as lake:
                        build.main()
                        lake.assert_called_once_with(
                            ["lake", "--rehash", "--no-build", "build", "Previous", *roots],
                            cwd=build.ATLAS, check=True)
                    self.assertFalse(output.exists())
                    self.assertFalse((dest / "lake.zip").exists())
                for root in build.BUILDS:
                    shutil.rmtree(root)


if __name__ == "__main__":
    unittest.main()
