# Atlas verification programme

29 December 2026 · [Through lag 420](FRONTIER420.md) · [Patch replay](PATCH.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **558 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean) and [106](Frontier420.lean) cases give 539 flexible and 19 rigid results. This covers every frontier spelling through lag 420. All numerical entrance tests matched. The other 328 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. The 820 others are still open. [Patch replay](PATCH.md) extends the tools shared with priority 3. |

## Verified progress toward frontier entrances

The [Lean schedule](Frontier420/Schedule.lean) keeps the longest checked prefix for each of 538 spellings. It counts 296 at move 256, 135 at move 512, 106 at move 1,024 and [one at move 16,384](Patch/LLRRRRLRRLRLRLRR.lean). These account for **269,824 moves**, leaving 1,031,194,378,729 moves across those separate walks. [The exact partition](Frontier420/Coverage.lean) identifies the original 20 with no prefix on this schedule. Partial walks leave the unconditional total unchanged.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 539 | 19 | 558 |
| Survey prediction only in this project | 1,136 | 12 | 1,148 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root for the full ledger, a [filterable offline tracker](tracker.py) and the new 106-row CSV with source links. Use a new output file and a new viewer directory. Omit `--tracker` for just the ledger. It checks the disjoint exports against the pinned survey, verifies numerical receipt summaries against all five frontier exports and checks this breakdown by status. This command does not simulate the blank walks. See the [study report](FRONTIER420.md#reproduction) for numerical replay commands.

## Recommended next work

* For priority 3, the next 77 cases through lag 576 require 38,666 period departures, close to the 38,710 just checked. They would bring the frontier total to 635.
* For priority 4, test the cost of using a checkpoint in later proofs. Compare shorter patch chains and full moving checkpoints on the same 16,384-move control. Measure the time to recheck, compiled size and literal size independently. Use an extended walk to test the best candidates.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
