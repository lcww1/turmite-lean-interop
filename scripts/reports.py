"""Write draft-2 reference reports or compare an independent JSON Lines batch."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
PROFILE = "literal-square-draft-2"
PACKET = ROOT / "examples" / PROFILE
MANIFEST_SHA256 = "5e97a9f5fc5c2d5fe7654764b8697b74dcb6956018093663fca63d0bf48336d6"


def batch():
    """Identify the published bytes before selecting modes or parsing certificates."""
    data = (PACKET / "manifest.json").read_bytes()
    if hashlib.sha256(data).hexdigest() != MANIFEST_SHA256:
        raise ValueError("unexpected draft-2 manifest SHA-256")
    rows = json.loads(data)
    cases = PACKET / "cases"
    if len(rows) != 29 or set(rows) != {p.name for p in cases.glob("*.json")}:
        raise ValueError("expected the 29 published draft-2 inputs")
    inputs = {}
    for name, target in rows.items():
        raw = (cases / name).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != target["sha256"] or digest in inputs:
            raise ValueError(f"{name}: changed or duplicate certificate bytes")
        inputs[digest] = name, raw, target.pop("mode", None) == "step", target
    return inputs


def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("duplicate report key")
    return obj


def reject(token):
    raise ValueError(f"invalid JSON constant {token}")


def compare(inputs, lines):
    seen = set()
    for line_number, line in enumerate(lines, 1):
        report = json.loads(line, object_pairs_hook=unique, parse_constant=reject)
        if not isinstance(report, dict):
            raise ValueError(f"line {line_number}: expected an object")
        digest = report.get("sha256")
        if not isinstance(digest, str) or digest not in inputs:
            raise ValueError(f"line {line_number}: missing or unknown sha256")
        name, _, _, expected = inputs[digest]
        if digest in seen:
            raise ValueError(f"{name}: duplicate report")
        seen.add(digest)
        for field in ("checker", "version"):
            if field not in report:
                raise ValueError(f"{name}: missing {field}")
        # Comparing JSON values keeps false, 0 and 0.0 distinct inside witnesses.
        for field, value in expected.items():
            if field not in report or json.dumps(report[field]) != json.dumps(value):
                raise ValueError(f"{name}: expected {field}={value!r}, got {report.get(field)!r}")
        if expected["result"] == "counterexample":
            # Only the telemetry shape is required. The manifest omits its value.
            span = report.get("replayed")
            if not (isinstance(span, list) and len(span) == 2 and
                    all(type(t) is int for t in span) and 0 <= span[0] <= span[1]):
                raise ValueError(f"{name}: missing or invalid replayed interval")
    missing = [inputs[key][0] for key in inputs if key not in seen]
    if missing:
        raise ValueError("missing reports for " + ", ".join(missing))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", metavar="FILE", help="compare JSON Lines in any order, - for stdin")
    args = parser.parse_args()
    inputs = batch()
    if args.compare is None:
        import certificate
        for _, data, step, _ in inputs.values():
            print(json.dumps(certificate.report(data, step)))
        return
    if args.compare == "-":
        compare(inputs, sys.stdin)
    else:
        with open(args.compare, encoding="utf-8") as source:
            compare(inputs, source)
    print(f"Matched all {len(inputs)} reports.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"Packet check failed: {error}")
