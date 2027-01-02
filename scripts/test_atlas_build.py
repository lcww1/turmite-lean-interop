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


if __name__ == "__main__":
    unittest.main()
