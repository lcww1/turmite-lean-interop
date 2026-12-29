# Atlas verification programme

29 December 2026 · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Long control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **844 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean) and [19](Frontier2060.lean) cases give 825 flexible and 19 rigid results. This covers the frontier through lag 2,060. All numerical entrances matched. The remaining 42 are predicted flexible. |
| 4. Extend proofs from blank | **5 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The 818 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 818 open cases and all 886 frontier cases together give the 1,704 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier2060/Schedule.lean) keeps the longest proved blank prefix for each of 824 spellings.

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
| 65,536 | 24 | 1,572,864 |
| 131,072 | 19 | 2,490,368 |
| [2,097,152](Mega2.lean) | 1 | 2,097,152 |
| **Total** | **824** | **8,776,239** |

These walks require **1,573,058,863,673 more moves** to reach their proposed clocks. The [partition](Frontier2060/Coverage.lean) identifies the first 20 (one flexible and 19 rigid) outside this schedule. The increase of **3,538,944 moves** consists of 2,490,368 for the new 19 and another 1,048,576 on the control. The timing variants overlap a previously proved segment and contribute no additional moves. The increase in unconditional coverage comes entirely from the separate twelve-letter example.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,174 | 2 | 3,176 |
| Lean proof conditional on entrance, numerical entrance matched | 825 | 19 | 844 |
| Survey prediction only in this project | 848 | 12 | 860 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,704 spellings still lacking unconditional blank proofs, 1,690 are primitive. The survey predicts 1,659 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) includes a slider covering 63 starts for the twelve-letter example, all 281 new phase thresholds, earlier phase and reuse comparisons and the [timings](MODULES.md). The command also writes annotated CSVs for the latest 19, the preceding 24, 31 and 35, and the earlier translations. Omit `--tracker` for the ledger alone. The script checks twelve sets of numerical receipts against Lean exports. See [reproduction](FRONTIER2060.md#reproduction) for the full simulations.

## Recommended next work

1. **Apply the general proofs to a pair of primitive rules.** The two earliest remaining full onsets in priority 4 give a natural comparison. [LLLLLLRRRRR](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L120) has period 78 and recorded onsets 194, 195, 205. [LLLLLLRLRLR](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L116) has period 82 and onsets 190, 191, 209. In [numerical checks](REVIEW2060.md#next-candidates) both first pass the rectangle test at **259**, in the same 4 × 7 box. Extract a reusable version of the [corner argument](TwelveAll.lean#L119) and prove or refute the two proposed classifications from blank.
2. **Extend priority 3 through lag 3,048.** The next 14 cases contain 36,330 period departures and 41,318,492,106 moves to the proposed clocks. They would bring coverage to 858 of 886 and leave 28 panels.
3. **Extend the long control to 4,194,304 moves** at spacing 512. Keep the longest endpoint per spelling. Given the distance to the proposed entrance, continue measuring the cost of independent kernel replay before scaling up.
4. **Measure selective imports and rebuilds.** Compare local tiles with tile sharing over small groups of adjacent modules. Include recompilation after one internal change and verify the unchanged endpoint. Keep boundary snapshots local unless there is a measured benefit to sharing them. The [current study](MODULES.md) measures complete builds and imports.

The original east-frontier certificates and the comparison between the literal LR result and Boersma’s separate classical proof remain open interoperability work.
