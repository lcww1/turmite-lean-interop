# Check a square-lattice ant with another reader

**literal-square-draft-2** · 29 inputs · Python 3.9+ · standard library only

Two ants can trace the same path and read different colours. This packet tests
exactly what repeats for a single cyclic L/R ant on a finitely painted square grid.
It includes the [profile](docs/CertificateProfile.md), a [reference reader](scripts/certificate.py),
the [original files](examples/literal-square-draft-2/cases) and their
[expected reports and byte hashes](examples/literal-square-draft-2/manifest.json).

## Try it offline

With the ZIP and its companion checksum in one directory, run
`shasum -a 256 -c literal-square-draft-2.zip.sha256` on macOS or
`sha256sum -c literal-square-draft-2.zip.sha256` on Linux.
Unzip `literal-square-draft-2.zip` and open its `literal-square-draft-2` directory.
The same commands work from the combined repository root. No Lean installation,
network connection or extra Python package is needed.

```sh
python3 -B scripts/test_certificate.py
python3 -B scripts/test_packet.py
python3 -B scripts/reports.py > reference.jsonl
python3 -B scripts/reports.py --compare reference.jsonl
```

Expect 12 reader tests, 4 comparison tests and `Matched all 29 reports.`
The last command checks the reference output against the manifest. The meaningful
next test uses your own reader.

## See why the observable matters

```sh
cases=examples/literal-square-draft-2/cases
python3 -B scripts/certificate.py "$cases"/llrllr-pose-38-anchor-*.json "$cases"/llrllr-pose.json
```

For `LLRLLR`, the positions at moves 38 and 56 differ by the claimed shift
(−1,−1). The incoming headings differ. Both anchors return a counterexample
at 38, with `[[3,-1,0,1],[2,-2,2,5]]`. The third file starts the pose claim
at 39 and passes. Full observations, including the phase read before writing,
translate from 55. A failed sufficient test alone leaves the claim open.

## Compare an independent reader

1. Read the [profile](docs/CertificateProfile.md) and the raw bytes of all 29 files.
   Compute SHA-256 before parsing, including for malformed inputs. Keep whitespace
   and line endings intact. Read the literal word without shortening it.
2. Use step mode only for the two entries marked `"mode":"step"` in the manifest.
   They are `client.json` and `start05-lrll.json`. The mode selects how to run a
   case and is never required as a report field.
3. Write one UTF-8 JSON object per line, including `sha256`, `checker`, `version`,
   `result` and the applicable report fields. Order is free. Supply each digest once.
   For the output shape, see `reference.jsonl` from the first exercise.

```sh
python3 -B scripts/reports.py --compare my-reader.jsonl
```

Use `--compare -` to read from standard input. A mismatch exits with a nonzero
status. The comparator checks every field listed by the manifest. Extra diagnostics
are welcome. For counterexamples it compares **SHA-256, result, method, anchor,
first failing clock and ordered witness pair**. Keep your actual `replayed`
interval in the report. Different counterexample endpoints are allowed. Replay
intervals in other manifest entries remain exact.

| Expected result | Files | What it means |
| --- | ---: | --- |
| `verified-infinite` | 10 | Replay and a sufficient propagation test passed |
| `counterexample` | 3 | A specific comparison failed |
| `evidence-not-verified` | 2 | The given evidence leaves the claim unresolved |
| `invalid-input` | 11 | The input violates the profile |
| `finite-only` | 2 | A single step was checked |
| `hypotheses-match` | 1 | The blank LLRR theorem premises match, with `kernel: not-run` |

The Python reader makes no Lean kernel claim. The [separate LLRR procedure](docs/CertificateProfile.md#theorem-evidence)
requires a pinned TurmiteLean checkout. A successful report comparison establishes
agreement on these files. It cannot establish general verifier correctness.

## Provenance and feedback

Liam Welsh · [MIT licence](LICENSE). The 29 inputs, manifest, reference reader,
reader tests and LLRR instance come unchanged from
[393e7cdd](https://github.com/lcww1/turmite-lean-interop/tree/393e7cddb1bf6ad9f1be7057c90de173a84be575).
The profile links to that revision for source files outside the packet.
This guide and the report comparison tools accompany the original material.

[Bartosz Naskręcki’s reader matched all 29 inputs](https://github.com/nasqret/langton/issues/1#issuecomment-8258380296).
[Henrique Balieiro confirmed Start05](https://github.com/nasqret/langton/issues/1#issuecomment-8236792858).
To [report a disagreement](https://github.com/lcww1/turmite-lean-interop/issues),
include the filename, exact input hash, profile, reader version and first differing
field. A small case from your own work is also welcome.
