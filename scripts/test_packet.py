"""Regression tests for the standalone report comparator. Python 3.9+."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

import reports


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = reports.batch()
        cls.script = str(Path(reports.__file__))
        cls.lines = subprocess.check_output([sys.executable, "-B", cls.script]).splitlines()
        cls.rows = {cls.inputs[row["sha256"]][0]: row for row in map(json.loads, cls.lines)}

    def check(self, edits):
        rows = dict(self.rows)
        for name, changes in edits.items():
            rows[name] = dict(rows[name], **changes)
        reports.compare(self.inputs, map(json.dumps, rows.values()))

    def test_alternate_reader(self):
        self.assertEqual(len(self.lines), 29)
        lines = []
        endpoints = {"llrllr-pose-38-anchor-54.json": 72, "llrllr-pose-38-anchor-55.json": 74,
                     "llrllr-observation-39.json": 68}
        for name, row in reversed(self.rows.items()):
            item = dict(row, checker="alternate", version="2", extra="diagnostic")
            if name in endpoints:
                item["replayed"] = [0, endpoints[name]]
            lines.append(json.dumps(item))
        output = subprocess.check_output([sys.executable, "-B", self.script, "--compare", "-"],
                                         input="\n".join(lines), text=True)
        self.assertIn("Matched all 29", output)

    def test_counterexample_fields(self):
        name = "llrllr-pose-38-anchor-54.json"
        pair = self.rows[name]["pair"]
        for change in [dict(t=39), dict(pair=pair[::-1]), dict(pair=[[3,-1,0,1],[2,-2,2,4]]),
                       dict(pair=[[3,-1,False,1],pair[1]]), dict(t=38.0), dict(sha256="0"*64),
                       dict(method="tight-rectangle-v1"), dict(anchor=55),
                       dict(result="evidence-not-verified"), dict(replayed=None)]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check({name: change})

    def test_remaining_targets(self):
        for name, change in [("llrllr-observation.json", dict(replayed=[0, 72])),
                             ("llrllr-pose-early-rays.json", dict(replayed=[0, 72])),
                             ("llrllr-pose-early-rays.json", dict(reason="pose failed")),
                             ("llrr-exclusion.json", dict(kernel="checked")),
                             ("client.json", dict(read=True))]:
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.check({name: change})

    def test_batch_integrity(self):
        for lines, error in [(self.lines[:-1], "missing reports"),
                             (self.lines + self.lines[:1], "duplicate report"),
                             ([b'{"x":0,"x":1}'], "duplicate report key"),
                             ([b'{"x":NaN}'], "invalid JSON constant"),
                             ([b'[]'], "expected an object")]:
            with self.assertRaisesRegex(ValueError, error):
                reports.compare(self.inputs, lines)
        for key in ("checker", "version", "sha256", "replayed", "t", "pair"):
            rows = self.rows.copy()
            name = "llrllr-observation-39.json"
            rows[name] = {k: v for k, v in rows[name].items() if k != key}
            with self.subTest(key=key), self.assertRaises(ValueError):
                reports.compare(self.inputs, map(json.dumps, rows.values()))


if __name__ == "__main__":
    unittest.main()
