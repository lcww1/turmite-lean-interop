# Review of the 45 cases, interval proofs and control

29 December 2026 · [Results](FRONTIER876.md) · [Interval reuse](INTERVALS.md) · [Four priorities](PROGRESS.md)

## Independent checks

A separate Codex agent reconstructed the frontier set from the pinned Atlas Git objects. It selected 45 of the 886 spellings by lag alone and checked the original certificate hashes and the 583 packed intervals. The checks covered masked closure, signed displacement, least translating lag, primitivity, visit minima, alternative offsets and the nine survey fields. The agent independently enumerated the 1,568 matches and compared them with the exported records. Catalogue coverage is a computational check against a fixed inventory. Lean proves the classification and totals for explicit lists.

Starting from blank, the numerical campaign ran 67,661,655,722 moves to the 45 proposed entrances. The checker compared the saved tapes with the Lean export, covering 192,268 ordered phase comparisons on 8,732 rays. All [receipts](frontier876-replay.csv) matched. Changing a required phase caused rejection for each spelling. None of the 45 entrance hypotheses has been discharged in Lean.

Other agents developed the interval and observation proofs, the extended control and the timing comparison. All 36 main timed modules and six follow-up modules compiled and passed a separate kernel replay against built imports. The two rounds followed opposite orders. The recorded wall times are exploratory measurements on a busy machine.

## Claude Code review

Two read-only Claude Code CLI reviews used model identifier `claude-opus-5-5` with tools disabled. The first examined proposed proofs and failure modes. The second compared the draft reports, selected proof and verifier sources and both timing datasets. These were source reviews. The model did not execute the proofs or examine the prior literature.

| Review question | Action taken |
| --- | --- |
| Does every logged operation occur in an accepted plan? | Added [`Indexed`](Frontier876/Index.lean), [generated proofs](generate_bindings.py) and [`indexed_logs`](Frontier876/Verified.lean) binding all logs to checked plans, including the source certificate, timestamps and hit order. [`Translation`](Frontier876/Link.lean) separately certifies the behaviour at those times on the blank walk. |
| Can there be uncounted sources? | After the second review, indexed the accepted plans by all the track counters. Lean checks source coverage in both directions and [counts 980 distinct logged source times](Frontier876/Verified.lean) after deduplication within each word. |
| Are the claims scoped correctly? | Clarified the displacement keys, prior survey predictions, split baseline, order of the frequent-source trials and the 823-spelling denominator. Fixed a link to the control. |
| Do the tests exercise both kinds of local operation? | Added [positive examples](Frontier876/Tests.lean) for exact and turn-based hits, plus a case where a duplicate entry cannot be used to count reads. The 45-word search uses the turn-based variant throughout. |
| Can the search drop or double-count a match? | The [generator](generate_interval.py) rejects repeated, misaligned and out-of-order targets. The [independent reconstruction](verify_876.py) checks each entry and every boundary, including the portion after a rule’s last translation. Sources before move 256 are excluded. |
| Does the control add another rule? | Its [prefix](Frontier876/Schedule.lean) replaces the prior length. The full schedule is matched against the rows in Lean and the old export in Python. [Negative tests](Double.lean) perturb individual tiles and poses. The lower bounds come from nonzero cells in the final tape. |
| Do reused moves measure a speedup? | Separated the opening transfers and translated targets. Timings distinguish compilation, which includes kernel checking, from a second module replay. The benchmark checks the same frame and states. The frequent-source comparison is exploratory. |

## Reproduction record

* An isolated source checkout rebuilt the cumulative study and the new interval tests. A second numerical run matched both shortest entrances, at 103,516,854 and 122,602,512 moves. The full ledger, two CSV exports, offline HTML and both benchmark reports reproduced byte for byte.
* The root library check with fresh kernel replay and downstream import passed. The library [example](../../docs/IntervalReplay.md) compiled in the study. The [main verifier](verify_876.py) passed 487 named axiom checks, reconstructed 1,440 full snapshots and matched the 1,568 translations, 6,831 unequal reads, 45 records and 715 prefix lengths.
* The [control verifier](verify_double.py) passed 290 named axiom checks, tested the import boundary of the final block and independently reconstructed the 257 checkpoints from the enlarged handoff through the endpoint. Some named checks overlap the main verifier.
* Fresh replay of `Frontier876.Comparisons` covered all 45 case files, classification batches and line comparisons with dependencies. The remaining new modules passed ordinary kernel replay against their imports. The [workflow](../../.github/workflows/check.yml) requests a cumulative `--fresh` replay. That single full-history command was not repeated locally.
* The [ledger](progress.py) checks the survey crosswalk, the eight sets of frontier receipts and the combined totals. Offline browser tests checked all 11 filters and their CSV sizes, the 177 rule views and links to all 1,568 step-through comparisons. The [trace check](tracker.py) reconstructs every displayed path and every paired phase.
