"""Build a reproducible, stand-alone draft-2 ZIP and a sibling SHA-256 file."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZipFile, ZipInfo

from reports import PROFILE, ROOT, batch

# The manifest pins all inputs. Keep its reference implementation and proof
# instance tied to lcww1/turmite-lean-interop at 393e7cdd as well.
PINS = {
    "scripts/certificate.py": "ac93d03b634497b6726a6114e8ecc58f2b1975b03a8e88e84321be7553f70c7d",
    "scripts/test_certificate.py": "515aff022f365c7fce2e01838b9fcabbb1a90cc2d7b608700504f5507141a5e4",
    f"examples/{PROFILE}/LLRR.lean": "cd03e19917474216e74d9117b4bd43962d73d4785f41fdd0313f54bd33c75528",
}


def files():
    # Deliberate allowlist. Never glob the checkout into the distribution.
    inputs = batch()
    paths = ["LICENSE", "docs/CertificateProfile.md", "scripts/reports.py",
             "scripts/test_packet.py", f"examples/{PROFILE}/manifest.json", *PINS]
    payload = {name: (ROOT / name).read_bytes() for name in paths}
    for name, digest in PINS.items():
        if hashlib.sha256(payload[name]).hexdigest() != digest:
            raise ValueError(f"{name}: unexpected draft-2 bytes")
    payload["README.md"] = (ROOT / "PACKET.md").read_bytes()
    for name, raw, _, _ in inputs.values():
        payload[f"examples/{PROFILE}/cases/{name}"] = raw
    return payload


def build(out):
    payload = files()
    out.mkdir(parents=True, exist_ok=True)
    path = out / f"{PROFILE}.zip"
    with ZipFile(path, "w") as archive:
        for name, data in sorted(payload.items()):
            # ZipInfo fixes the epoch and uses stored bytes across zlib versions.
            info = ZipInfo(f"{PROFILE}/{name}")
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    checksum = f"{digest}  {path.name}\n"
    path.with_suffix(".zip.sha256").write_bytes(checksum.encode("ascii"))
    print(checksum, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="output directory")
    build(parser.parse_args().output)
