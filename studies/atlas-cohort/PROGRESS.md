# Atlas verification programme

29 December 2026 · [Through lag 726](FRONTIER726.md) · [Local reuse](LOCAL.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **690 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean) and [55](Frontier726.lean) cases give 671 flexible and 19 rigid results. This covers every frontier spelling through lag 726. All numerical entrance tests matched. The other 196 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. The 820 others are still open. [Local replay](LOCAL.md) extends the tools shared with priority 3. |

## Verified progress toward frontier entrances

The [Lean schedule](Frontier726/Schedule.lean) keeps the longest proved blank prefix for each of 670 spellings.

| Moves per prefix | Rules | Moves proved |
| ---: | ---: | ---: |
| 256 | 295 | 75,520 |
| 512 | 135 | 69,120 |
| 1,024 | 106 | 108,544 |
| [1,327](LocalStudy/Transfer.lean) | 1 | 1,327 |
| 2,048 | 77 | 157,696 |
| 4,096 | 55 | 225,280 |
| 65,536 | 1 | 65,536 |
| **Total** | **670** | **703,023** |

These walks still require **1,306,151,177,389 moves** to reach their proposed clocks. The [partition](Frontier726/Coverage.lean) identifies the original 20 (one flexible and 19 rigid) with no prefix on this schedule. The two encodings of the long walk contribute one prefix. Partial walks leave the unconditional total unchanged.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 671 | 19 | 690 |
| Survey prediction only in this project | 1,004 | 12 | 1,016 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root for the full ledger, a [filterable offline tracker](tracker.py) and the new 55-row CSV with source links and 271-row translation log. Use a new output file and a new viewer directory. Omit `--tracker` for just the ledger. It checks the disjoint exports against the pinned survey, verifies numerical receipt summaries against all seven frontier exports and checks this breakdown by status. This command does not simulate the blank walks. See the [study report](FRONTIER726.md#reproduction) for numerical replay commands.

## Recommended next work

* For priority 3, the next 45 cases through lag 876 contain 35,830 period departures. Their proposed clocks sum to 67,661,655,722 moves. They would bring the frontier total to 735 of 886.
* For priority 4, extend the control to 131,072 moves in independent blocks. Use regular checkpoints by default. Test whether local reuse can work inside a checkpoint interval without serialising the full board at every match. Measure against regular replay on a quiet host.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
