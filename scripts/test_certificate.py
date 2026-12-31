"""Run with python3 -B scripts/test_certificate.py from the repository root."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

import certificate as reader

SCRIPT = Path(reader.__file__)
PACKET = SCRIPT.parents[1] / "examples" / reader.PROFILE
CASES = PACKET / "cases"
MANIFEST = json.loads((PACKET / "manifest.json").read_bytes())


def load(name):
    return json.loads((CASES / (name + ".json")).read_bytes())


def check(doc, step=False):
    return reader.report(json.dumps(doc).encode(), step)


class Packet(unittest.TestCase):
    def assert_manifest_match(self, expected, report):
        keys = expected.keys() - {"mode"}
        if expected["result"] == "counterexample":
            self.assertIn("replayed", report)  # Telemetry, even for an early exit.
            keys.discard("replayed")
            self.assertEqual(keys, {"sha256", "result", "method", "anchor", "t", "pair"})
        for key in sorted(keys):
            self.assertIn(key, report)
            # JSON distinguishes integer 0 from false, including inside witness rows.
            self.assertEqual(json.dumps(report[key]), json.dumps(expected[key]), key)

    def test_distributed_bytes_and_cli(self):
        self.assertEqual(set(MANIFEST), {p.name for p in CASES.glob("*.json")})
        for step in (False, True):
            names = [k for k, row in MANIFEST.items() if (row.get("mode") == "step") == step]
            args = [sys.executable, str(SCRIPT)] + (["--step"] if step else [])
            lines = subprocess.check_output(args + [str(CASES / k) for k in names]).splitlines()
            self.assertEqual(len(lines), len(names))
            for name, line in zip(names, lines):
                with self.subTest(name=name):
                    self.assert_manifest_match(MANIFEST[name], json.loads(line))

    def test_counterexample_replay_endpoints(self):
        for name, reference, other in [
            ("llrllr-observation-39.json", 74, 68),
            ("llrllr-pose-38-anchor-54.json", 89, 72),
            ("llrllr-pose-38-anchor-55.json", 73, 74),
        ]:
            with self.subTest(name=name):
                report = reader.report((CASES / name).read_bytes())
                self.assertEqual(report["replayed"], [0, reference])
                self.assertNotIn("replayed", MANIFEST[name])
                self.assert_manifest_match(MANIFEST[name], dict(report, replayed=[0, other]))

    def test_manifest_mismatches(self):
        name = "llrllr-pose-38-anchor-54.json"
        report = reader.report((CASES / name).read_bytes())
        report["replayed"] = [0, 72]
        for change in [dict(t=39), dict(pair=report["pair"][::-1]),
                       dict(pair=[[3, -1, 0, 1], [2, -2, 0, 5]]),
                       dict(pair=[[3, -1, False, 1], [2, -2, 2, 5]]),
                       dict(result="evidence-not-verified"), dict(sha256="0" * 64),
                       dict(method="tight-rectangle-v1"), dict(anchor=55)]:
            with self.subTest(change=change), self.assertRaises(AssertionError):
                self.assert_manifest_match(MANIFEST[name], dict(report, **change))
        for name in ("llrllr-pose.json", "llrllr-pose-early-rays.json"):
            with self.subTest(name=name), self.assertRaises(AssertionError):
                self.assert_manifest_match(MANIFEST[name], dict(MANIFEST[name], replayed=[0, 72]))

    def test_pose_38_and_ray_reset(self):
        for a, outcome in [(54, "evidence-not-verified"), (55, "verified-infinite")]:
            with self.subTest(anchor=a):
                doc = load(f"llrllr-pose-38-anchor-{a}")
                expected = load("llrllr-pose")
                expected["claim"]["T"] = 38
                expected["evidence"]["anchor"] = a
                self.assertEqual(doc, expected)
                result = check(doc)
                self.assertEqual((result["result"], result["t"]), ("counterexample", 38))
                self.assertEqual(result["pair"], [(3, -1, 0, 1), (2, -2, 2, 5)])
                # Drop only the failed comparison to isolate the ray test.
                doc["claim"]["T"] = 39
                control = check(doc)
                self.assertEqual(control["result"], outcome)
                if a == 54:
                    self.assertEqual(control["reason"], "reset failed")

    def test_exact_fixed_lag_onsets(self):
        for word, p, v, clocks in [
            ("llr", 18, [-1, -1], [38, 39, 39]),
            ("llrllr", 18, [-1, -1], [38, 39, 55]),
            ("rl", 104, [-2, -2], [9976, 9977, 9977]),
        ]:
            doc = load(word + "-observation")
            a = clocks[-1]
            trace, _, _ = reader.replay(doc, a+p, a)
            self.assertEqual([trace[-1][i] - trace[a][i] for i in (0, 1)], v)
            if word == "rl":
                self.assertEqual(trace[1][:3], (1, 0, 1))
            for obs, t in zip(("position", "pose", "observation"), clocks):
                case = load(word + "-" + obs)
                self.assertEqual(case["claim"], dict(kind="translates", observable=obs,
                                                     shift=v, period=p, T=t))
                self.assertEqual(check(case)["result"], "verified-infinite")
                # The same later proof cannot rescue the failed comparison at T-1.
                case["evidence"]["anchor"] = a
                case["claim"]["T"] -= 1
                result = check(case)
                self.assertEqual((result["result"], result["t"]), ("counterexample", t-1))
            if word == "llrllr":
                self.assertEqual([(t, trace[t][3], trace[t+p][3]) for t in range(39, 55)
                                  if trace[t][3] != trace[t+p][3]],
                                 [(50, 4, 1), (51, 3, 0), (54, 5, 2)])

    def test_boxes_at_finite_anchors(self):
        for word, p, shift in [("llr", 18, [-1, -1]), ("llr", 36, [-2, -2]),
                               ("llrllr", 18, [-1, -1])]:
            doc = load(word + "-observation")
            doc["evidence"]["method"] = "tight-rectangle-v1"
            for t in range(38, 160):
                doc["claim"].update(T=t, period=p, shift=shift)
                success = t >= 56 or (word == "llr" and p == 18 and 39 <= t <= 51)
                self.assertEqual(check(doc)["result"] == "verified-infinite", success,
                                 (word, p, t))

    def test_painted_box(self):
        doc = load("llr-painted-box")
        self.assertEqual(doc["evidence"]["method"], "tight-rectangle-v1")
        for method in ("tight-rectangle-v1", "forward-rays-v1"):
            doc["evidence"]["method"] = method
            self.assertEqual(check(doc)["result"], "verified-infinite")
            blank = check(dict(doc, paint=[]))
            self.assertEqual((blank["result"], blank["t"]), ("counterexample", 38))
            self.assertEqual(check(dict(doc, paint=doc["paint"][::-1]))["result"], "invalid-input")

    def test_start05_mirror_and_control(self):
        left = load("start05-lrll")
        right = dict(left, word="RLRR", paint=[[1, 0, 3]])
        mirror, _, board = reader.replay(left, 6743, 0)
        original, _, other = reader.replay(right, 6743, 0)
        self.assertEqual(mirror, [(-x, y, -h % 4, i) for x, y, h, i in original])
        self.assertEqual(board, {(-x, y): i for (x, y), i in other.items()})
        self.assertEqual(mirror[-1][:3], (-24, -15, 3))
        blank, _, _ = reader.replay(dict(left, paint=[]), 18, 0)
        self.assertEqual((mirror[1][3], blank[1][3]), (3, 0))
        self.assertEqual([t for t in range(19) if mirror[t][:3] != blank[t][:3]], [18])

    def test_distant_paint(self):
        doc = load("llr-observation")
        # A mark 10^16 shifts beyond the first departure cannot affect a
        # short replay. Both tests must still inspect that part of the ray.
        k = 10**16
        doc["paint"] = [[2-k, -1-k, 1]]
        for method in ("forward-rays-v1", "tight-rectangle-v1"):
            doc["evidence"]["method"] = method
            self.assertEqual(check(doc)["result"], "evidence-not-verified")
        # Include support from either boundary, with the second shifted back.
        for b, f in [({(0, 4): 1}, {}), ({}, {(0, 6): 1})]:
            self.assertFalse(reader.reset(b, f, {(0, 0)}, (0, 2)))
        for z in [(0, -2), (0, 3), (1, 2)]:
            self.assertFalse(reader.on_ray(z, (0, 0), (0, 2)))

    def test_strict_start_and_numbers(self):
        doc = load("client")
        self.assertEqual(check(doc)["result"], "invalid-input")
        x = 2**53 + 1
        doc.update(ant=[x, -5], paint=[[x-1, -5, 1], [x, -5, 1]])
        self.assertEqual(check(doc, True)["next_pose"], (x+1, -5, 1))
        for change in [dict(word=""), dict(word="lr"), dict(heading=True), dict(heading=4),
                       dict(ant=[1.0, 2]), dict(paint=[[0, 0, True]]), dict(paint=[[1, 2, -1]]),
                       dict(paint=[[0, 0, 1, 1]]), dict(profile="literal-square-draft-1")]:
            self.assertEqual(check(dict(doc, **change), True)["result"], "invalid-input")
        for raw in [b'{"heading": 0,' + json.dumps(doc).encode()[1:],
                    json.dumps(doc).encode().replace(b'"heading": 2', b'"heading": 2e0')]:
            self.assertEqual(reader.report(raw, True)["result"], "invalid-input")

    def test_reader_limits(self):
        doc = load("llr-observation")
        # A 640-digit heading reaches schema validation. A longer token stops decoding.
        self.assertEqual(check(dict(doc, heading=10**639))["result"], "invalid-input")
        for change in (dict(heading=10**640), dict(ant=[10**640, 0])):
            result = check(dict(doc, **change))
            self.assertEqual((result["result"], result["reason"]),
                             ("evidence-not-verified", "reader budget"))
        raw = json.dumps(doc).encode()
        for data in [b"\xef\xbb\xbf" + raw, raw.replace(b'"period":', b'"period":18,"period":')]:
            self.assertEqual(reader.report(data)["result"], "invalid-input")

    def test_scope(self):
        doc = load("llrr-exclusion")
        self.assertEqual(check(doc)["kernel"], "not-run")
        axioms = doc["evidence"]["allowed_axioms"]
        for names in (axioms[::-1], axioms + ["sorryAx"]):
            changed = dict(doc["evidence"], allowed_axioms=names)
            self.assertEqual(check(dict(doc, evidence=changed))["result"], "evidence-not-verified")
        self.assertIn(doc["evidence"]["statement"], (PACKET / "LLRR.lean").read_text())
        for change in [dict(paint=[[0, 0, 1]]), dict(word="LLLL"), dict(heading=1),
                       dict(ant=[0, 1]), dict(evidence=dict(doc["evidence"], commit="main"))]:
            self.assertEqual(check(dict(doc, **change))["result"], "evidence-not-verified")
        doc = load("llr-observation")
        for change in [dict(period=17), dict(shift=[1, 1])]:
            altered = dict(doc, claim=dict(doc["claim"], **change))
            self.assertEqual(check(altered)["result"], "counterexample")
        doc["evidence"]["anchor"] = 38
        self.assertEqual(check(doc)["result"], "invalid-input")


if __name__ == "__main__":
    unittest.main()
