# Atlas verification programme

29 December 2026 · [Shared onset at 259](PAIR259.md) · [All intervals](PAIR-ALL.md) · [Corner theorem](CORNER.md) · [Through lag 3,048](FRONTIER3048.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md)

Earlier studies · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Two-million control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **858 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean) and [14](Frontier3048.lean) cases give 839 flexible and 19 rigid results. This covers the frontier through lag 3,048. All numerical entrances matched. The remaining 28 are predicted flexible. |
| 4. Extend proofs from blank | **7 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. The 816 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 816 open cases and all 886 frontier cases together give the 1,702 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier3048/Schedule.lean) keeps the longest proved blank prefix for each of 838 spellings.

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
| 262,144 | 14 | 3,670,016 |
| [4,194,304](Mega4.lean) | 1 | 4,194,304 |
| **Total** | **838** | **14,543,407** |

These walks require **1,614,371,588,611 more moves** to reach their proposed clocks. The [partition](Frontier3048/Coverage.lean) identifies the first 20 (one flexible and 19 rigid) outside this schedule. The increase of **5,767,168 moves** consists of 3,670,016 for the new 14 and another 2,097,152 on the control. The timing variants overlap a previously proved segment and contribute no additional moves. The increase in unconditional coverage comes entirely from the two 11-letter examples.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,176 | 2 | 3,178 |
| Lean proof conditional on entrance, numerical entrance matched | 839 | 19 | 858 |
| Survey prediction only in this project | 832 | 12 | 844 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,702 spellings still lacking unconditional blank proofs, 1,688 are primitive. The survey predicts 1,657 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) compares the two walks at 127 starts. It also shows their minimum shared box at simultaneous period boundaries, the twelve-letter example, all 206 new phase thresholds and the [incremental timings](INCREMENTAL.md). The command writes annotated CSVs for the latest 14 cases, the preceding 19, 24, 31 and 35, and earlier translations. Omit `--tracker` for the ledger alone. Thirteen sets of numerical receipts are checked against Lean exports. See [reproduction](FRONTIER3048.md#reproduction) for the full simulations.

## Recommended next work

1. **Test the corner obstruction at drift (2,2).** The earliest remaining observation onset in priority 4 is 233 for [LLLLLLRRRRLRL](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L354). Prove or refute the proposed 210, 211, 233, **291** classification. [The projected lag bound](CORNER.md#a-lag-bound-for-larger-drifts) already guarantees a 90-move window. [Numerical evidence](REVIEW3048.md#next-candidate) places the two forcing departures within it. For an independent least-period proof exclude a 90-step translation as well.
2. **Extend priority 3 through lag 3,884.** The next 11 cases contain 37,654 period departures and 27,604,701,803 moves to the proposed clocks. They would bring coverage to 869 of 886 and leave 17. Keep the proved prefixes and numerical entrance tests separate.
3. **Extend the long control to 8,388,608 moves** at spacing 512. Preserve the proved support count and check each new first exit. Count only the longest endpoint. The 102,375,435-move entrance would still be 93,986,827 moves away.
4. **Measure verification costs on larger frames.** Split repacking and support counts into smaller certified blocks. Compare peak memory and kernel replay time with [the present control](MEGA4.md). Keep tile data local by default and try [pairwise sharing](INCREMENTAL.md) for adjacent blocks consumed together.

The original east-frontier certificates and the comparison between the literal LR result and Boersma’s separate classical proof remain open interoperability work.
