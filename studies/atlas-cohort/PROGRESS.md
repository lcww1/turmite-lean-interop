# Atlas verification programme

29 December 2026 · [Through lag 256](FRONTIER256.md) · [Sparse replay](SPARSE.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **317 of 886 conditional** | The [first 20](Frontier.lean), [next 126](ShortFrontier.lean) and [latest 171](Frontier256.lean) give 298 flexible and 19 rigid cases, including all 306 through lag 256. All 317 entrances matched numerically. Lean verifies 256 blank moves on each of the last 297. The remaining 569 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. [Sparse replay](SPARSE.md) independently verifies the same two segmented executions. [Mixed replay](Frontier256/Checked.lean) reuses each dense prefix on wider boards. The 820 other records remain open. |

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 298 | 19 | 317 |
| Survey prediction only in this project | 1,377 | 12 | 1,389 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv` from the repository root for the full ledger. It checks the disjoint exports against the pinned survey, verifies numerical receipt summaries against all three frontier exports and checks this breakdown by status. This command does not simulate the blank walks. See the [study report](FRONTIER256.md#reproduce) for numerical replay commands.

## Recommended next work

* For priority 3, the next 135 candidates with 256 < p ≤ 320 cover 38,506 departures. This is comparable to the latest 38,692. Use the same panel and entrance checks.
* For priority 4, retain dense replay as the default. Test a verified moving local window that preserves cells outside the working region. First compare compiled size, time and memory on the two controls and an increasingly long prefix of the shortest new transient, `LLRRRRLRRLRLRLRR` (102,375,435 moves to the proposed entrance). A full run awaits evidence of practical scaling.
* Preserve the remaining open work on the original east-frontier certificates. The classical LR result here uses the literal walker directly. A comparison with Boersma's separate classical proof remains useful for interoperability.
