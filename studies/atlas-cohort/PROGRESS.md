# Atlas verification programme

29 December 2026 · [Four onsets with drift (2, 2)](THIRTEEN.md) · [Every lag and start](THIRTEEN-ALL.md) · [Through lag 3,884](FRONTIER3884.md) · [8,388,608 moves](MEGA8.md) · [Repacking](REPACK.md) · [Review](REVIEW3884.md)

Previous round · [Shared onset at 259](PAIR259.md) · [All intervals](PAIR-ALL.md) · [Corner theorem](CORNER.md) · [Through lag 3,048](FRONTIER3048.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md)

Earlier studies · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Two-million control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **869 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean), [14](Frontier3048.lean) and [11](Frontier3884.lean) cases give 850 flexible and 19 rigid results. This covers the frontier through lag 3,884. All numerical entrances matched. The remaining 17 are predicted flexible. |
| 4. Extend proofs from blank | **8 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. The 815 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 815 open cases and all 886 frontier cases together give the 1,701 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier3884/Schedule.lean) keeps the longest proved blank prefix for each of 849 spellings.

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
| 524,288 | 11 | 5,767,168 |
| [8,388,608](Mega8.lean) | 1 | 8,388,608 |
| **Total** | **849** | **24,504,879** |

The scheduled walks require **1,641,966,328,942 more moves** to reach their proposed clocks. The [partition](Frontier3884/Coverage.lean) identifies 20 other frontier records outside the schedule. The increase of **9,961,472 moves** consists of 5,767,168 for the new 11 and another 4,194,304 on the control. The repacking trials reuse an earlier endpoint and add no moves. The [new classification from blank](THIRTEEN.md) is separate from the frontier schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,177 | 2 | 3,179 |
| Lean proof conditional on entrance, numerical entrance matched | 850 | 19 | 869 |
| Survey prediction only in this project | 820 | 12 | 832 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,701 spellings still lacking unconditional blank proofs, 1,687 are primitive. The survey predicts 1,656 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the 13-letter walk. Compare the states at 233 and 413, then advance to 290 and 291. The tracker includes a control for board sizes in the mirror study, the earlier shared-rectangle example, 165 new phase thresholds, [repacking measurements](REPACK.md) and annotated CSVs. Omit `--tracker` for the ledger alone. Fourteen sets of numerical receipts are compared with Lean exports. See [reproduction](FRONTIER3884.md#reproduction) for the full simulations.

## Recommended next work

1. **Test a family with one right turn.** The next two priority 4 starts are [ten Ls followed by R](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L112) and [eleven Ls followed by R](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L182). The Atlas credits earlier reports for both. At the listed periods 164 and 180 with drift (−2, −2), a numerical check finds a 5 × 4 departure box at 248 and 272 respectively, one move after each observational onset. Check the literature on the family before generalising. Can one proof cover both signs of the drift and establish the one-move delay uniformly?
2. **Extend priority 3 through lag 6,668.** The next seven rows have 37,220 period departures and 17,404,838,004 moves to their proposed entrances. They would bring coverage to 876 of 886 and leave ten. Compare the cost of doubling the prefix length with the progress it buys.
3. **Take the control to 16,777,216 moves** at spacing 512, checking each new frame exit and the exact endpoint support. Its entrance at 102,375,435 would still be 85,598,219 moves away.
4. **Replicate the low-memory joins.** Alternate whole-frame checks and the two segmented variants in a balanced order. Test whether keeping row functions opaque during joins remains effective on the 256 × 256 frame. Separate compiler time, kernel time and peak resident memory.

The original east-frontier certificates and the comparison between the literal LR result and Boersma’s separate classical proof remain open interoperability work.
