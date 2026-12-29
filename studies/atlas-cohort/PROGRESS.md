# Atlas verification programme

29 December 2026 · [Through lag 1,296](FRONTIER1296.md) · [Checkpoint spacing](SPACING.md) · [Long control](OCTA.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **801 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean) and [31](Frontier1296.lean) cases give 782 flexible and 19 rigid results. This covers the frontier through lag 1,296. All numerical entrances matched. The remaining 85 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. The 820 others are still open. The [control](OCTA.md) and [spacing experiments](SPACING.md) develop tools shared with priority 3. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 820 open cases and all 886 frontier cases together give the 1,706 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier1296/Schedule.lean) keeps the longest proved blank prefix for each of 781 spellings.

| Moves per prefix | Rules | Moves proved |
| ---: | ---: | ---: |
| 256 | 295 | 75,520 |
| 512 | 135 | 69,120 |
| 1,024 | 106 | 108,544 |
| [1,327](LocalStudy/Transfer.lean) | 1 | 1,327 |
| 2,048 | 75 | 153,600 |
| 4,096 | 53 | 217,088 |
| 8,192 | 49 | 401,408 |
| 16,384 | 35 | 573,440 |
| 32,768 | 31 | 1,015,808 |
| [524,288](Octa.lean) | 1 | 524,288 |
| **Total** | **781** | **3,140,143** |

These walks require **1,488,678,375,278 more moves** to reach their proposed clocks. The [partition](Frontier1296/Coverage.lean) identifies the first 20 (one flexible and 19 rigid) outside this schedule. The increase of **1,277,952 moves** consists of 1,015,808 for the new 31 and another 262,144 on the control. The timing variants overlap a previously proved segment and contribute no additional moves. Partial walks leave the unconditional total unchanged.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 782 | 19 | 801 |
| Survey prediction only in this project | 893 | 12 | 905 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Choose new paths. The command produces the ledger, [offline tracker](tracker.py), annotated 31-row table and earlier lag-1,124 exports. Omit `--tracker` for the ledger alone. The tracker compares all 461 nonzero starting phase choices for the 31, the five checkpoint spacings and the control’s four frame changes. The script checks ten sets of frontier receipts against Lean exports. See [reproduction](FRONTIER1296.md#reproduction) for separate numerical simulations.

## Recommended next work

* For priority 3, the next 24 cases through lag 1,662 contain 35,470 period departures. Their clocks total 51,687,342,196 moves. They would bring coverage to 825 of 886 and leave 61.
* Extend the long control to 1,048,576 moves. Try 512-move checkpoints as a storage and time compromise. Confirm the comparison across rules with different writing patterns. The present measurements cover one segment on one spelling.
* For priority 4, try `LLLLLLLLRRR` (period 156). Its [Atlas record](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L114) has the earliest reported full onset among the 820 open rows, at move 179. The record credits the volunteer Langton’s Ant Project (rule 1,792, highway 174) and Tim McNamara’s rectangle certificate. Check whether that certificate can supply the propagation proof after the short blank walk. The long control is part of priority 3, so extending it cannot change the 3 of 823 count.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
