# Atlas verification programme

29 December 2026 · [Through lag 576](FRONTIER576.md) · [Checkpoint reuse](REUSE.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **635 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean) and [77](Frontier576.lean) cases give 616 flexible and 19 rigid results. This covers every frontier spelling through lag 576. All numerical entrance tests matched. The other 251 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. The 820 others are still open. [Checkpoint reuse](REUSE.md) extends the tools shared with priority 3. |

## Verified progress toward frontier entrances

The [Lean schedule](Frontier576/Schedule.lean) keeps the longest proved blank prefix for each of 615 spellings.

| Moves per prefix | Rules | Moves proved |
| ---: | ---: | ---: |
| 256 | 296 | 75,776 |
| 512 | 135 | 69,120 |
| 1,024 | 106 | 108,544 |
| 2,048 | 77 | 157,696 |
| 32,768 | 1 | 32,768 |
| **Total** | **615** | **443,904** |

These walks still require **1,169,037,078,131 moves** to reach their proposed clocks. The [partition](Frontier576/Coverage.lean) identifies the original 20 with no prefix on this schedule. The two encodings of the long walk contribute one prefix. Partial walks leave the unconditional total unchanged.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 616 | 19 | 635 |
| Survey prediction only in this project | 1,059 | 12 | 1,071 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root for the full ledger, a [filterable offline tracker](tracker.py) and the new 77-row CSV with source links. Use a new output file and a new viewer directory. Omit `--tracker` for just the ledger. It checks the disjoint exports against the pinned survey, verifies numerical receipt summaries against all six frontier exports and checks this breakdown by status. This command does not simulate the blank walks. See the [study report](FRONTIER576.md#reproduction) for numerical replay commands.

## Recommended next work

* For priority 3, the next 55 cases through lag 726 have 35,706 period departures. They would bring the frontier total to 690 of 886. Their proposed clocks sum to 137,114,358,377 moves, close to the numerical work in this batch.
* For priority 4, check an additional 32,768 moves on the long control in independently importable blocks. Measure full and incremental kernel replay on a quiet host. Test reuse of repeated local computations before scaling toward the shortest outstanding entrances.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
