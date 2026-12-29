# Sources and checks

This project accompanies [One ant path, every multiple of 18](../README.md). Liam Welsh directed the study. OpenAI Codex developed the adapter, diagonal classification, onset and counterexample proofs, audit and documentation. The sources below supply the original semantics, projection, finite certificates and general interoperability theorems.

## Revisions

* [TurmiteLean Interop v0.1.0](https://github.com/lcww1/turmite-lean-interop/tree/27665fe58a1cd49eb1028ecab27c78dd52feb853), Liam Welsh. Lake fetches the public package. [lakefile.toml](lakefile.toml) specifies the tag and [lake-manifest.json](lake-manifest.json) records its resolved commit. See its [NOTICE](https://github.com/lcww1/turmite-lean-interop/blob/27665fe58a1cd49eb1028ecab27c78dd52feb853/NOTICE.md) for Oliver Boersma's Steady formalism and additional credits. The example imports the bridge without the speed development.
* [TurmiteLean short powers](https://github.com/lcww1/turmite-lean/blob/764a3c617c38149d0c51793cbf034d2f296c6066/studies/short-powers/Power.lean), Liam Welsh. The original study uses an isolated project combining [coverage](https://github.com/lcww1/turmite-lean/tree/764a3c617c38149d0c51793cbf034d2f296c6066/studies/coverage) with the short-powers Memory directory. The same module layout is staged under [Upstream](Upstream/), containing only the required Lean files. See the [upstream license](Upstream/LICENSE).
* [LLRLLR certificate](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/LLRLLR.lean), Liam Welsh. The [study's verification script](https://github.com/lcww1/turmite-lean/blob/764a3c617c38149d0c51793cbf034d2f296c6066/studies/verification/check_prefix.py) identifies this historical revision. That file imports the shared prefix checker included from coverage. It is recompiled here, including its finite kernel checks.
* [sources.csv](sources.csv) records the SHA-256, original path, revision and local module path for every included Lean source. The historical projects targeted Lean 4.34.1. This project re-elaborates the required sources under Lean 4.37.1.

## Module adaptations

The hashes in the table refer to the original bytes at the cited revisions. To use Lean's module system here, each file gains a `module` header, uses `public import` for its imports and opens an `@[expose] public section`. The public `Checked` structure in [PrefixCertificate.lean](Upstream/TurmiteLean/Highways/PrefixCertificate.lean) refers to internal helpers. Six definitions (`unshift`, `onRay`, `footprint`, `onRays`, `support` and `resetOnRays`) and their three decision instances drop the `private` modifier. The statements and proof bodies are unchanged.

The [verifier](scripts/verify.py) reverses these edits in memory, checks all 37 original SHA-256 hashes and rejects unexpected files. With `--online`, it also compares the recovered bytes directly with the pinned GitHub sources. No old compiled artifacts are imported. The project builds only the material needed for this study.

## Mechanical checks

* Run `python3 -B scripts/verify.py --fresh` here. [GitHub Actions](../../../.github/workflows/check.yml) runs the same command on a new checkout. [Examples.lean](Examples.lean) imports the entire proof development, including the [diagonal classification](PowerTransfer/Coding.lean).
* [Proof dependencies and axiom reports](evidence/audit.txt) record the output of `lake env lean Audit.lean`. The audit checks compiled proof bodies for 22 direct dependencies and compares 19 axiom reports. The verifier also scans for placeholders and native decision oracles.
* Run `python3 -B scripts/verify.py --fresh --online` for the additional source comparison using curl. The Lean toolchain and Interop release are separate dependencies.

## Optional independent finite check

[Golly observations](evidence/golly.csv) record 20 independent RuleLoader endpoint runs, grouped into 10 comparisons. They used Golly 5.0 on an Apple M2 and the external Turmite Golly bridge v1 with the exact six-phase rule `LLRLLR`. Each run starts at time zero. The script checks the position, incoming heading and phase beneath the head at T, T + 18, T + 1 and T + 19 where T = 55 + 18q. All five marks gave reads 2 and 5 at the final failure and 5 and 5 on the next comparison. Headings are numbered clockwise from north = 0. Coordinates are east and north positive.

Run `python3 -B scripts/golly_check.py "/path/to/Turmite Golly"` where the external bridge and its pinned macOS runner are installed. The optional script stages the bridge in a fresh temporary folder and writes CSV to standard output. No Golly sources or binaries are bundled.

These endpoints provide a check on physical time, coordinates and phase. They do not measure visited history or establish infinite repetition. The all-time conclusions, general powers and infinite initial tape are proved in Lean.
