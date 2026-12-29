# Review of the 35 panels, long control and frequent sources

29 December 2026 · [Classifications](FRONTIER1124.md) · [Benchmark](FREQUENT.md) · [Control](QUAD.md) · [Progress](PROGRESS.md)

## Independent checks

A separate Codex agent reconstructed the frontier inventory from the pinned Atlas Git objects, selected the 35 additions by lag and checked the upstream hashes. It checked 575 packed intervals, masked closure, signed displacement, least lag, primitivity, visit counts, alternative offsets and all nine survey fields. The crosswalk to an external catalogue is computational. Lean proves the finite roster results for the explicit lists.

The numerical campaign ran every new spelling from blank to its proposed clock, a total of 58,698,745,463 moves. All 35 poses and 217,292 ordered phase comparisons matched the Lean export. Flipping one bit of a required phase for each rule caused rejection in all 35 cases. The [saved receipts](frontier1124-replay.csv) describe the numerical checks. They do not prove any of the 35 blank entrances.

Other agents developed the control, the tracker and the timing harness. The [control audit](verify_quad.py) compared all 514 complete states, including the imported handoff, against a simulation storing unreduced visit counts. The [frontier audit](verify_1124.py) checks all 2,240 new scheduled snapshots, including the five borrowed openings, and the 68 longer-plan translations. The second frequency search covers the full 770-word screen. The 299 observations at the shorter horizon overlap the longer experiment for one spelling.

## Claude Code review

Two read-only Claude Code CLI reviews used model identifier `claude-opus-5-5` with tools disabled. The first examined selected source files, timing data and draft documentation. The second checked the revised schedule, longer timings and numerical claims. It prompted direct links to the [coarse minimum proof](Frontier1124/Compare01.lean#L24-L26) and the [numerical count checks](tracker.py#L107-L124). Neither review executed proofs or searched the literature.

| Issue raised | Resolution |
| --- | --- |
| Scope of the timings | Identify the common four-cell, all-left motif. Report order, shared machine load and peak resident memory. Added a [longer comparison](LONGTIMING.md) for lag 1,112 with two identical direct controls per round. |
| Source counts and correspondence | Added [per-source counts and alignment](Frontier1124/Samples.lean) in Lean. The [generator](generate_frequency.py) checks the entire list of actions interval by interval against the timed sources. Earliest-source selection and the external screen remain computational. |
| Meaning of a different read | Count unequal phases and show that they map to equal turns. The [pointwise proof](Frontier1124/Verified.lean) handles every departure in a fully differing pair. |
| Overlap with existing prefix proofs | Promoted four longer blank proofs into the [schedule](Frontier1124/Schedule.lean), gaining 20,480 moves. One proof duplicated the previous length and one was shorter. The updated schedule verifies the same rows and entrance windows in order. |
| Control and trial descriptions | Restricted the padding theorem comment to the proved lower bound. Corrected the order description to six rounds in three mirrored pairs. |

## Reproduction record

* The [main verifier](verify_1124.py) passed 322 named axiom checks and matched all nine survey fields on each of the 35 records. The [control verifier](verify_quad.py) passed 563. Some names overlap. The prior [lag-876 verifier](verify_876.py) also passed after the shared generator refactoring.
* An isolated source tree reused the earlier lag-876 Lake build cache and rebuilt the additions. It simulated the two shortest entrances again, at 105,130,398 and 144,106,662 moves. The ledger, offline HTML and both tracker exports reproduced byte for byte.
* Fresh kernel replay passed separately for `Frontier1124.Comparisons`, `Frontier1124.Extensions`, the initial `Frontier1124.Samples` and `Quad`. Additional modules passed replay against their imports, including the updated `Samples` with per-source counts and the final schedule, coverage and combined proof. The [workflow](../../.github/workflows/check.yml) requests one cumulative `--fresh` replay of `Frontier1124.Verified`. The single cumulative replay was not run locally.
* The [ledger](progress.py) checks all nine sets of numerical receipts before producing the [tracker](tracker.py). Browser tests covered the 12 filters and CSV sizes, 212 detail views, 1,636 linked trace comparisons, the frequency slider, timing and control panels and stepping through the example. The slider changes the numerical count. Only the fixed cutoff of 16 has the new frequency proofs.
* The 72 timed runs in the six-rule comparison and 18 in the longer comparison compiled and passed separate kernel replay. Both reports reproduced on a second machine. Input tests rejected 29 malformed variants per comparison. Timing and resident memory remain measurements.
