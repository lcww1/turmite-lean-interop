# Atlas verification programme

29 December 2026 · [Through lag 320](FRONTIER320.md) · [Moving replay](MOVING.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **452 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean) and [135](Frontier320.lean) cases give 433 flexible and 19 rigid classifications, covering all 447 entries through lag 320. The 452 numerical entrances matched. The remaining 434 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. [Moving replay](MOVING.md) and [sparse replay](SPARSE.md) verify the same two segmented walks. The 820 other records remain open. |

## Verified progress toward frontier entrances

The [Lean schedule](Frontier320/Schedule.lean) keeps each spelling’s longest proof. The 432 checked prefixes consist of 296 through move 256, 135 through move 512 and [one through move 4,096](Moving/LLRRRRLRRLRLRLRR.lean). These account for **148,992 moves**, leaving 799,146,179,498 moves across those separate walks. The original 20 panel records have no blank prefix in the schedule. None of these partial results increases the count from blank.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 433 | 19 | 452 |
| Survey prediction only in this project | 1,242 | 12 | 1,254 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv` from the repository root for the full ledger. It checks the disjoint exports against the pinned survey, verifies numerical receipt summaries against all four frontier exports and checks this breakdown by status. This command does not simulate the blank walks. See the [study report](FRONTIER320.md#reproduction) for numerical replay commands.

## Recommended next work

* For priority 3, 106 more cases through lag 420 cover 38,710 period departures, close to the 38,506 just completed. That batch would bring the frontier total to 558.
* For priority 4, compare ways to certify a long continuation without restating the whole board at every boundary. Start with the existing 4,096-move proof and require exact preservation of untouched tiles. Benchmark increasing lengths against dense replay and keep the full entrance out of scope until the cost is understood.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
