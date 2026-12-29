# Verification record for lag 3,884

29 December 2026 · [Research note](THIRTEEN.md) · [Theorems](THIRTEEN-ALL.md) · [Frontier](FRONTIER3884.md) · [Progress](PROGRESS.md)

## Blank walk, all lags and attribution

* Lean 4.37.1 checked [the fixed-lag evidence](Thirteen/Case.lean) and the [mirror exit family](Thirteen/Exit.lean). The [first verifier](verify_thirteen.py) checked 51 named declarations, 14 snapshots, three panels, negative tests, survey fields and the pinned period trace. It compared 1,023 even board sizes in steps of four with an independent walk.
* The [second verifier](verify_thirteen_all.py) checked 25 declarations and six literal boxes. A direct walk with unreduced counts matched all 3,605 start and lag combinations and 950 interval tests. Fresh kernel replay passed on the complete [Thirteen](Thirteen.lean) import closure. The earlier [shared-rectangle proof](PairAll.lean) also passed fresh replay after the [finite gap argument](Corner/Gap.lean) was factored out.
* The [pinned McNamara comparison](THIRTEEN.md#attribution-and-checks) checked the two source tables and ran the original Python checker on 471 supplied starts for the mirror. Its first success at 291 agrees with the theorem. The proof of minimality quantifies over all lags and drifts. The archived observation is a finite-board exit. We found no row for this rule or its mirror in the pinned rectangle table.

Two read-only Claude Code reviews examined supplied source excerpts and prose. The first checked the onset argument, half-period obstruction, exit arithmetic and attribution. It prompted an explicit proof that all three conflicts are unflagged, clearer descriptions of the second 7 × 10 certificate and the even-board origin, and an explicit limit on what the upstream checker comparison establishes. The historical route to discovering 291 is not inferred from the cross-check.

The second reviewed the quadrant condition, eight edge witnesses, floor formulas and scope of minimality. It observed that the lower bound on the first competitor's lag could be weakened. The final interval theorem only requires the lower bound at the later endpoint. The [area theorem](Thirteen.lean) now states the optimal windows with unrestricted competing panels and lags. Lean checked the revised statements. Neither review was a kernel check or a new search for historical priority.

## Conditional classifications and blank prefixes

The pinned Atlas inventory has 886 distinct frontier spellings. An independent pass checked that they coincide with the case files and the entry tables. For the 11 additions it checked each [source digest](frontier3884-sources.csv), the import and diagnostic changes, all 595 packed legs, the 37,654 departures and the nine survey fields. It grouped visits by advancing sites out of the departure box in full drift steps, and separately by perpendicular determinant.

The [numerical entrance checks](frontier3884-replay.csv) used complete tapes after 27,604,701,803 simulated moves. There were 7,063 rays, 81,736 comparisons and 36,914 distinct sites summed over the rules. Corrupting the first marked phase in each panel was rejected. Repeating the two shortest walks independently reproduced their receipts. These replays are evidence for the pending entrance hypotheses.

The [combined verifier](verify_3884.py) regenerated the certificates, passed 135 named dependency checks and matched the 849 prefix lengths. It independently compared 5,643 full snapshots, four shared openings and 22 offset lists. The [cumulative build](Frontier3884/Verified.lean) passed with cached earlier dependencies. Kernel replay covered 36 new frontier modules and the four final schedule, coverage, residue and consolidation modules. The per-module source hashes for the 36 matched the working tree.

## Long control and memory

* For [Mega8](MEGA8.md) the packed-tile and cellwise generators agreed on all 264 generated modules. Kernel replay covered all 266 control and repacking modules. Their source hashes matched the local files. The audit checked 8,541 declarations. Direct simulation matched 8,204 snapshots at 8,198 times, including all five frame changes.
* One generated isolation test exceeded Lean's recursion depth with 262 excluded declarations in a single block. The test now emits groups of at most 48 names. It passed for both the 524,288 and 8,388,608 endpoints. We also replaced a stale cached copy of the corner theorem with the current source and repeated the combined build from the staged tree.
* The [repacking study](REPACK.md) checks three ways to prove the same 4,194,304-move endpoint and support. Each proof passed kernel replay and was connected to the complete walk. The [measurements](repack-benchmark.csv) contain 16 balanced observations and four exploratory observations. The M2 pilot stopped under memory pressure before producing a sample. All reported timings are from the M5 Pro under shared load. The memory change is more consistent than the wall-time change.

The new frontier and control modules were replayed against built dependencies. A fresh replay of every historical frontier dependency and the hosted CI run are outside this local verification. [CI](../../.github/workflows/check.yml) requests the full cumulative replay. The external catalogue, numerical simulations, resource measurements and browser exports remain computational checks.

## Offline outputs

The [ledger](progress.py) reconciles all 4,880 records against Lean exports and checks each receipt set. Two runs produced identical ledgers. Rendering the exported data on the M2 and generating the full tracker on the M5 produced byte-identical HTML and CSV files. Browser checks exercised all 23 filters and their CSV downloads, 1,473 phase comparisons, 1,636 linked replay views, all 83 new timeline starts and the archive-size control. The [standalone diagram](thirteen_view.py) passed checks at 472 times for each of the two candidate lags, including its nine box ranges. The four research-note import examples also compiled.
