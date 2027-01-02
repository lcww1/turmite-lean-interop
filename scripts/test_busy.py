"""Offline importer tests. Set BUSY_JSON to also check all 112 pinned starts."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import busy_geometry as geometry
import certificate as cert
import import_busy as busy
import reports

# Record 4 from busy.SOURCE, including the original order.
EXAMPLE = dict(black=[[-4, 0], [-5, 2]], steps=87485, by="tomarigi", when="2026-12-09",
               source="https://github.com/To-marigi/langtons-ant-highway/blob/v1.0.0/sparse_m11_k2.json")


class Rays(unittest.TestCase):
    def test_exact_signed_rays(self):
        sites = {(0, 0), (4, -4)}
        for cell, ok in [((2, -2), False), ((-20000, 20000), False),
                         ((-1, 1), True), ((6, -6), True), ((2, 2), True)]:
            with self.subTest(cell=cell):
                shifted = (cell[0] - 2, cell[1] + 2)
                self.assertEqual(busy.reset({cell}, set(), sites, (-2, 2)), ok)
                self.assertEqual(busy.reset(set(), {shifted}, sites, (-2, 2)), ok)
                self.assertTrue(busy.reset({cell}, {shifted}, sites, (-2, 2)))
        with self.assertRaisesRegex(ValueError, "zero shift"):
            busy.reset(set(), set(), sites, (0, 0))

    def test_against_reference_reset(self):
        rng = Random(104)

        def points():
            return {(rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(8)}

        for dx in range(-2, 3):
            for dy in range(-2, 3):
                if dx == dy == 0:
                    continue
                for _ in range(50):
                    before, after, sites = points(), points(), points()
                    expected = cert.reset(dict.fromkeys(before, 1), dict.fromkeys(after, 1),
                                          sites, (dx, dy))
                    self.assertEqual(busy.reset(before, after, sites, (dx, dy)), expected)


class Geometry(unittest.TestCase):
    def test_geometry_and_paint(self):
        # tomarigi's record 1, replayed with vector headings.
        row = dict(black=[[-1, 2]], steps=46181)
        v, phase, pairs, _ = geometry.analyse(row)
        self.assertEqual((v, phase), ((2, 2), 40))
        self.assertEqual(busy.check(row), (list(v), pairs[1]))
        trace, before, _ = geometry.replay(row)
        paint = geometry.canonical_paint(trace, before)
        self.assertEqual(len(paint), 22)
        seed = dict(ant=[0, 0], heading=0, paint=[[*c, 1] for c in paint], word="RL")
        obs, a, b = cert.replay(seed, 104, 0)
        sites, drift = geometry.path(geometry.CYCLE)
        self.assertEqual([r[:2] for r in obs[:-1]], sites)
        self.assertEqual(obs[-1], (2, -2, 0, 1))
        self.assertTrue(cert.reset(a, b, sites, drift))
        # A change far beyond the block leaves the pose intact but breaks the reset.
        altered = dict(seed, paint=seed["paint"] + [[2000, -2000, 1]])
        same, changed, wrong = cert.replay(altered, 104, 0)
        self.assertEqual(same, obs)
        self.assertFalse(cert.reset(changed, wrong, sites, drift))

    def test_constructions(self):
        records = geometry.constructions()
        self.assertEqual(len(records), 22)
        self.assertEqual(geometry.digest(records), geometry.CONSTRUCTIONS_SHA256)

    def test_revisited_departures(self):
        trace, before, _ = geometry.replay(dict(black=[[-1, 2]], steps=46181))
        for j in sorted(set(range(104)) - set(geometry.LAST)):
            with self.subTest(phase=j):
                seed = geometry.construct(trace, before, j)
                bad = geometry.probe(seed, "observation", 101)
                self.assertEqual(bad["result"], "counterexample")
                if j == 4:
                    self.assertEqual(bad["t"], 112)

    def test_period_controls(self):
        self.assertFalse(geometry.winding_test(geometry.CYCLE * 2, (4, -4)))
        mirror = geometry.CYCLE.translate(str.maketrans("LR", "RL"))
        self.assertTrue(geometry.winding_test(mirror, (-2, -2)))
        with self.assertRaisesRegex(ValueError, "imprimitive"):
            geometry.canonical("LR" * 52)
        with self.assertRaisesRegex(ValueError, "zero shift"):
            geometry.winding_test(geometry.CYCLE, (0, 0))
        with self.assertRaisesRegex(ValueError, "open heading"):
            geometry.winding_test("LLR", (2, -2))

    def test_rays(self):
        # Return in a distant copy, off by one residue, or in the same block.
        self.assertEqual(geometry.last_indices([(0, -2000), (0, 0)], (0, -2)), [1])
        self.assertEqual(geometry.last_indices([(0, -2001), (0, 0)], (0, -2)), [0, 1])
        self.assertEqual(geometry.last_indices([(0, 1), (0, 1)], (2, 2)), [1])
        for a, b in [({(6, 6)}, set()), (set(), {(8, 8)})]:
            self.assertFalse(geometry.ray_reset(a, b, [(0, 0)], (2, 2)))


class Import(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.input = Path(tmp.name) / "busy.json"
        self.out = Path(tmp.name) / "batch"

    def supply(self, *rows):
        raw = busy.encode({"starts": rows})
        self.input.write_bytes(raw)
        return sha256(raw).hexdigest()

    def inspect(self, numbers):
        rows = json.loads(self.input.read_bytes())["starts"]
        provenance = json.loads((self.out / "provenance.json").read_bytes())
        self.assertEqual(provenance["sha256"], sha256(self.input.read_bytes()).hexdigest())
        self.assertEqual([entry["record"] for entry in provenance["starts"]], list(numbers))
        cases = self.out / "cases"
        manifest = json.loads((self.out / "manifest.json").read_bytes())
        self.assertEqual(set(manifest), {p.name for p in cases.iterdir()})
        self.assertEqual(len(manifest), 2 * len(numbers))
        inputs, summary, results = {}, [], Counter()
        for entry in provenance["starts"]:
            i = entry["record"]
            row = rows[i - 1]
            self.assertEqual(entry["original"], row)
            a = row["steps"]
            shift = None
            for label, t in (("onset", a), ("previous", a - 1)):
                name = entry[label]
                raw = (cases / name).read_bytes()
                doc = cert.parse(raw)
                self.assertEqual(doc["profile"], "literal-square-draft-2")
                self.assertEqual((doc["word"], doc["ant"], doc["heading"]), ("RL", [0, 0], 0))
                self.assertEqual(doc["paint"], sorted(p + [1] for p in row["black"]))
                if label == "onset":
                    shift = doc["claim"]["shift"]
                self.assertEqual(doc["claim"], dict(kind="translates", observable="observation",
                                                    period=104, shift=shift, T=t))
                self.assertEqual(doc["evidence"], dict(kind="replay-from-start",
                                                       method="forward-rays-v1", anchor=a))
                target = manifest[name]
                digest = sha256(raw).hexdigest()
                self.assertEqual(target["sha256"], digest)
                self.assertEqual((target["method"], target["anchor"]), ("forward-rays-v1", a))
                inputs[digest] = (name, raw, False, target)
                if t == a:
                    self.assertEqual(target["result"], "verified-infinite")
                    self.assertEqual(target["replayed"], [0, a + 104])
                else:
                    self.assertEqual((target["result"], target["t"]), ("counterexample", a - 1))
                    self.assertNotIn("replayed", target)
                    left, right = target["pair"]
                    self.assertEqual([right[0] - left[0], right[1] - left[1]], shift)
                    self.assertEqual((right[2] - left[2]) % 4, 2, f"start {i}")
                    self.assertNotEqual(left[3], right[3])
                    summary.append([i, a, shift, target["pair"]])

                actual = cert.report(raw)
                results[actual["result"]] += 1
                if a + 208 <= 100_000:
                    reports.compare({digest: inputs[digest]}, [json.dumps(actual)])
                else:
                    self.assertEqual((actual["result"], actual["reason"]),
                                     ("evidence-not-verified", "replay budget"))
        lines = (self.out / "reports.jsonl").read_bytes().splitlines()
        reports.compare(inputs, lines)
        for report in map(json.loads, lines):
            self.assertEqual(report["replayed"], [0, report["anchor"] + 104])
        return provenance, summary, results

    def test_single_record(self):
        digest = self.supply(dict(EXAMPLE, black=[], steps=9977), EXAMPLE)
        self.assertEqual(busy.import_busy(self.input, self.out, digest, 2), 1)
        provenance, _, results = self.inspect([2])
        self.assertNotIn("url", provenance)
        self.assertEqual(results, {"verified-infinite": 1, "counterexample": 1})
        with self.assertRaisesRegex(ValueError, "already exists"):
            busy.import_busy(self.input, self.out, digest)
        self.inspect([2])

    def test_record_1_onsets(self):
        # Record 1 from busy.SOURCE. Vary only the observable and claim clock.
        row = dict(black=[[-1, 2]], steps=46181, by="tomarigi", when="2026-12-09",
                   source="https://github.com/To-marigi/langtons-ant-highway/blob/v1.0.0/sparse_m11_k1.json")
        busy.import_busy(self.input, self.out, self.supply(row))
        doc = cert.parse((self.out / "cases/001-onset.json").read_bytes())
        self.assertEqual(doc["claim"], dict(kind="translates", observable="observation",
                                            period=104, shift=[2, 2], T=46181))
        self.assertEqual(doc["evidence"], dict(kind="replay-from-start",
                                               method="forward-rays-v1", anchor=46181))
        position_failure = [[-20, 31, 1, 0], [-18, 31, 1, 1]]
        pose_failure = [[-20, 30, 2, 1], [-18, 32, 0, 0]]
        trace, _, _ = cert.replay(doc, 46285, 46181)
        self.assertEqual([trace[46181], trace[46285]], [(-19, 30, 1, 1), (-17, 32, 1, 1)])
        for observable, onset, pair in (("position", 46180, position_failure),
                                        ("pose", 46181, pose_failure),
                                        ("observation", 46181, pose_failure)):
            for t in (onset, onset - 1):
                with self.subTest(observable=observable, t=t):
                    claim = dict(doc["claim"], observable=observable, T=t)
                    raw = busy.encode(dict(doc, claim=claim))
                    digest = sha256(raw).hexdigest()
                    target = dict(sha256=digest, method="forward-rays-v1", anchor=46181)
                    if t == onset:
                        target.update(result="verified-infinite", replayed=[0, 46285])
                    else:
                        target.update(result="counterexample", t=t, pair=pair)
                    inputs = {digest: (f"{observable}-{t}", raw, False, target)}
                    reports.compare(inputs, [json.dumps(cert.report(raw))])

    def test_black_origin_and_credit(self):
        # Record 43 from busy.SOURCE.
        row = dict(black=[[-1, 2], [0, -7], [0, 0], [1, -2], [4, -8], [8, -4], [9, -4]],
                   steps=500301, by="uriel", after="tomarigi", when="2026-12-31",
                   source="https://github.com/nasqret/langton/issues/1#issuecomment-8265152725")
        busy.import_busy(self.input, self.out, self.supply(row))
        _, summary, _ = self.inspect([1])
        self.assertEqual(summary, [[1, 500301, [-2, 2], [[-46, 42, 0, 0], [-48, 44, 2, 1]]]])

    def test_reject_malformed(self):
        for changes in (dict(steps=True), dict(steps=0), dict(steps=4_000_001),
                        dict(black=[[0, 0], [0, 0]]), dict(black=[[1, 2, 3]]),
                        dict(black=[[True, 0]]), dict(black=[[1.0, 2]]),
                        dict(black=[[0, -1_000_001]]), dict(black=[[i, 0] for i in range(65)]),
                        dict(heading=1), dict(after=[]), dict(source="")):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                busy.import_busy(self.input, self.out, self.supply(dict(EXAMPLE, **changes)))
        raw = busy.encode({"starts": [EXAMPLE], "heading": 2})
        self.input.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, "busy.json object"):
            busy.import_busy(self.input, self.out, sha256(raw).hexdigest())
        raw = b'{"starts":[],"starts":[]}'
        self.input.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            busy.import_busy(self.input, self.out, sha256(raw).hexdigest())
        with self.assertRaisesRegex(ValueError, "duplicate starting board"):
            busy.import_busy(self.input, self.out, self.supply(EXAMPLE, EXAMPLE))
        self.assertFalse(self.out.exists())

    def test_pin_and_budgets(self):
        digest = self.supply(EXAMPLE)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            busy.import_busy(self.input, self.out)
        for index in (0, 2):
            with self.assertRaisesRegex(ValueError, "record"):
                busy.import_busy(self.input, self.out, digest, index)
        for limit, reason in (("MAX_BYTES", "file"), ("MAX_TOTAL", "total"), ("MAX_BLACK", "live")):
            with patch.object(busy, limit, 3), self.assertRaisesRegex(ValueError, reason):
                busy.import_busy(self.input, self.out, digest)
        self.assertFalse(self.out.exists())

    def test_unread_obstacle_on_a_future_ray(self):
        # A black cell 1000 shifts ahead of the first departure from the
        # blank highway leaves the observed block intact but defeats reset.
        self.assertEqual(busy.check(dict(black=[], steps=9977))[0], [-2, -2])
        with self.assertRaisesRegex(ValueError, "reset failed, onset unresolved"):
            busy.check(dict(black=[[-2015, -1990]], steps=9977))

    def test_bad_second_start_leaves_no_batch(self):
        for steps, reason in [(9976, "pose"), (1, "reset failed"), (9978, "already translates")]:
            digest = self.supply(EXAMPLE, dict(EXAMPLE, black=[], steps=steps))
            with self.assertRaisesRegex(ValueError, f"start 2: .*{reason}"):
                busy.import_busy(self.input, self.out, digest)
            self.assertEqual(list(self.input.parent.iterdir()), [self.input])

    @unittest.skipUnless(os.environ.get("BUSY_JSON"), "set BUSY_JSON to the pinned dataset")
    def test_all_starts(self):
        self.input = Path(os.environ["BUSY_JSON"])
        self.assertEqual(busy.import_busy(self.input, self.out), 112)
        provenance, summary, results = self.inspect(range(1, 113))
        self.assertEqual(provenance["url"], busy.SOURCE)
        self.assertEqual(results, {"verified-infinite": 3, "counterexample": 3,
                                   "evidence-not-verified": 218})
        # Independent replay of the source snapshot. Order is [record, T, shift, pair].
        data = json.dumps(summary, separators=(",", ":")).encode()
        self.assertEqual(sha256(data).hexdigest(),
                         "6a76de3140c54194cc9ec126bc34c14760dbfc5a5779b1dab898085f31250125")


if __name__ == "__main__":
    unittest.main()
