"""Fast structural and fault tests. Never run a proof or a simulation here."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import atlas_ci as ci


class Contract(unittest.TestCase):
    def test_chain(self):
        producers = [name for names, _ in ci.CHAIN.values() for name in names]
        self.assertCountEqual(producers, [*ci.BLOCKS, *ci.ROWS, "side"])
        self.assertEqual(ci.inputs("frontier"), ci.inputs("m40") + ["m40"])
        self.assertEqual(ci.inputs("bench"), ["base"])
        self.assertEqual(set(ci.inputs("ledger")), set(producers) | set(ci.CHAIN) - {"ledger"})
        for part in ci.CHAIN:
            prior = ci.inputs(part)
            self.assertEqual(len(prior), len(set(prior)))
            self.assertNotIn(part, prior)

    def test_schedule_order(self):
        # Synthetic CSV for the actual reader. Swapping two unrelated rows keeps
        # lengths, uniqueness, clocks, pilot, control and both totals unchanged.
        sys.path.insert(0, str(ci.ATLAS))
        self.addCleanup(sys.path.pop, 0)
        from verify_schedule_sixteen import compare

        def csv(rows):
            return "rule,clock,steps\n" + "".join(row + "\n" for row in rows)

        pilot = "LLRRRLLLLLLRRLRL,100393112,16777216"
        rows = [f"fixture{i},1,1" for i in range(866)]
        rows[93] = pilot
        rows[238] = "LLRRRRLRRLRLRLRR,102375435,102375435"
        steps = 147851578 - 16777216 - 102375435 - 863
        clock = steps + 1675176353035 - (100393112 - 16777216)
        rows[0] = f"fixture0,{clock},{steps}"
        old = rows.copy()
        old[93] = "LLRRRLLLLLLRRLRL,100393112,8388608"
        compare(csv(old), csv(rows), csv([pilot]))
        rows[10], rows[11] = rows[11], rows[10]
        with self.assertRaisesRegex(ValueError, "Unexpected change to scheduled prefixes"):
            compare(csv(old), csv(rows), csv([pilot]))

    def test_tracked_sources(self):
        # Use Git, so this audit also works when the local review is sparse.
        tracked = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "HEAD"],
                                          cwd=ci.ATLAS, text=True).splitlines()
        sources = {p[:-5].replace("/", ".") for p in tracked if p.endswith(".lean")}
        for part, count in ci.BLOCKS.items():
            blocks = {m for m in sources if m.startswith(part + ".Block")}
            self.assertEqual(len(blocks), count, part)
            self.assertTrue(all(m.split(".Block")[1].isdigit() for m in blocks))
        for part in (*ci.ROWS, "side", *ci.CHAIN):
            self.assertFalse(set(ci.targets(part)) - sources, part)


class Handoff(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        lake = root / ".lake"
        self.build, self.inbox, self.outbox = lake / "build", lake / "incoming", lake / "outgoing"
        dirs = patch.multiple(ci, ATLAS=root, LAKE=lake, BUILD=self.build,
                              INBOX=self.inbox, OUTBOX=self.outbox)
        dirs.start()
        self.addCleanup(dirs.stop)
        env = patch.dict(os.environ, GITHUB_RUN_ATTEMPT="3")
        env.start()
        self.addCleanup(env.stop)
        self.key = {"tree": "a", "attempt": 3}
        for name in ci.targets("base"):
            src = root / (name.replace(".", "/") + ".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.touch()
            for rel in ci.products(name):
                f = self.build / rel
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_bytes(rel.encode())
        ci.publish("base", self.key)
        self.build.rename(lake / "producer")
        self.inbox.mkdir()
        self.box = self.inbox / ci.label("base")
        self.outbox.rename(self.box)
        self.olean = self.box / "lib/lean/Mega4.olean"

    def reject(self):
        with self.assertRaises(ValueError):
            ci.restore("bench", self.key)
        self.assertFalse(self.build.exists())

    def test_restore(self):
        ci.restore("bench", self.key)
        self.assertEqual((self.build / "lib/lean/Mega4.olean").read_bytes(), b"lib/lean/Mega4.olean")

    def test_single_flat_download(self):
        for child in self.box.iterdir():
            child.rename(self.inbox / child.name)
        self.box.rmdir()
        ci.restore("bench", self.key)
        self.assertTrue((self.build / "lib/lean/Mega4.olean").is_file())

    def test_stale(self):
        self.key["tree"] = "b"
        self.reject()

    def test_different_attempt(self):
        os.environ["GITHUB_RUN_ATTEMPT"] = "4"
        self.reject()

    def test_changed(self):
        self.olean.write_bytes(b"broken")
        self.reject()

    def test_missing(self):
        self.olean.unlink()
        self.reject()

    def test_extra(self):
        (self.box / "extra").touch()
        self.reject()

    def test_link(self):
        (self.box / "link").symlink_to(self.olean)
        self.reject()

    def test_duplicate(self):
        f = self.box / "manifest.json"
        data = json.loads(f.read_text())
        data["modules"] *= 2
        f.write_text(json.dumps(data))
        self.reject()


if __name__ == "__main__":
    unittest.main()
