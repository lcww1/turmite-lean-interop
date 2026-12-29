# All Atlas frontier cases through positional lag 256

[Next 135 cases](FRONTIER320.md) · [Lean classification](Frontier256.lean) · [Numerical receipts](frontier256-replay.csv) · [Prefix proofs](Frontier256/Checked.lean) · [Sparse experiments](SPARSE.md) · [Four priorities](PROGRESS.md)

**The 171 additional primitive spellings are all flexible on their certified panels.** Their conclusions about paths from blank remain conditional on reaching those panels. The independent blank simulations matched every proposed entrance. Together with the [first 20 cases](FRONTIER.md) and [next 126](SHORT.md), Lean now classifies **317 distinct primitive spellings** on the frontier, with 298 flexible and 19 rigid. The formal census covers 62,946 departures in their certified periods.

For each new row, Lean proves the exact least positive translating lag p, its drift and the minimum total visits to a sufficiently late site. Flexibility means that for every positive integer d there is a valid initial tape giving the **same entire path** with least observation period pd. Another such tape gives no observational highway. These alternatives allow infinite initial support. The blank tape itself has finite support and obeys the usual equivalence of the two highway definitions. The [general classification](../primitive-highways/Note.md) explains this distinction.

| Minimum visits | New spellings |
| ---: | ---: |
| 1 | 129 |
| 2 | 36 |
| 3 | 3 |
| 4 | 3 |
| **Total** | **171** |

## Selection and theorem scope

The external survey lists 174 frontier entries with 196 < p ≤ 256. Three rigid spellings at lags 200, 212 and 232 were already covered. The [verifier](verify_256.py) takes every frontier entry through 256, subtracts the earlier rosters and checks exact agreement with the proposed list. This gives 306 covered entries through 256, plus 11 longer rigid entries. The correspondence to the pinned files is a computational check. Lean counts literal words, so a shared trajectory or a symmetry does not collapse distinct spellings.

Import `Frontier256.Checked` from the study. In namespace `AtlasFrontier.Short.Through256` the main results are

* [`census`, `minima`, `distinct`, `totals` and `periods`](Frontier256.lean), which count the 171 new spellings, verify the 38,692 departures in their periods, and check the combined roster.
* [`classified` and `flexible`](Frontier256.lean), which cover the expanded panel unconditionally. Their blank conclusions require `r.Hit` at that record's own clock. No minimal entrance time is claimed.
* [`cutoffs` and `finite_check`](Frontier256/Windows.lean), which turn the infinite entrance comparison into a finite one given a bound on the earlier writes.
* [`prefixes` and `resume`](Frontier256/Resume.lean), which connect the correct 256-move checkpoint to each record. The [remaining obligation](Frontier/Resume.lean) requires the suffix departure bound, final pose and required tape readings.
* [`correspondence` and `tiled_prefix`](Frontier256/Checked.lean), which let a user resume **any of the 297** dense prefixes in a larger tiled frame. The [conversion proof](../../TurmiteInterop/ReplayTile.lean) preserves the full state and all earlier departure bounds without recomputing the prefix. The original 20 cases have no such prefix in this study.

## What was verified from blank

| Evidence for these 171 cases | Coverage |
| --- | ---: |
| C++ walks to the proposed clocks | 333,812,611,104 moves |
| Ray checks against the ordered Lean exports | 744,399 comparisons on 14,171 rays |
| Distinct queried sites summed separately per word | 257,767 |
| Kernel-checked blank prefixes, included in the C++ totals | 43,776 moves in 342 segments |
| Suffixes that still need Lean proofs | **333,812,567,328 moves** |

Each blank simulation started at the origin facing north. The [walker](replay_frontier.cpp) returned the final pose, the write bounds and all phases in that rectangle. The [comparison](verify_frontier.py) checked each flagged forward ray in order, including reads outside the original panel. A corrupted required phase was rejected on each of the 171 runs. The clocks range from 102,375,435 to 9,876,189,716. A receipt records the rectangle digest for reproducibility. These computations give numerical evidence for entrance. Lean keeps the explicit hypothesis.

The [dense checker](../../docs/SegmentedReplay.md) verified complete snapshots after 128 and 256 moves in each walk. Across the 126 and 171 batches that is 76,032 moves, with 529,385,473,508 still outstanding. These are sums over separate executions. The [sparse comparison](SPARSE.md) uses two previously completed walks, and adds no new blank-start classifications.

## Reproduce

From the repository root, use the pinned Lean toolchain, Python 3.10 or newer and a C++17 compiler for numerical runs.

```sh
python3 -B studies/atlas-cohort/verify_256.py --fresh --replay
```

This regenerates the Lean inputs in memory, checks source digests, audits 876 declarations and compiles the [mixed replay example](../../docs/SparseReplay.md). It also checks all 297 concrete lifted snapshots against a second generator on the aligned square [−72,72)². It compares all nine survey fields and the stored summaries, reruns the two shortest walks and replays the full proof closure in a fresh kernel. Omit `--replay` to skip the numerical reruns. Use `--all-replays` for all 171 walks serially or `--tapes DIRECTORY` for 171 saved `RULE.tape` outputs from the walker. These options repeat the corruption checks for the cases tested.

The [tracker](PROGRESS.md) links the other verification commands. The [review record](REVIEW256.md) distinguishes automated critique, independent recomputation and kernel replay.

## Sources and credits

The [manifest](frontier256-sources.csv) pins the 171 original MIT-licensed [Atlas cases](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The only case edits qualify one import and move two diagnostic commands to the audit. The [original adaptation](FRONTIER.md#sources-and-selection), [survey attribution](../primitive-highways/survey/README.md#attribution) and [research credits](../../NOTICE.md) apply here. In particular the visit argument builds on Atharva Jillhewar's drift classes and Tim McNamara's multicolour analysis. This work reuses existing highway certificates and adds formal classifications and prefix checks.
