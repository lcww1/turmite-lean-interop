# Atlas verification programme

30 December 2026 · [Short note](RESULTS-83886080.md) · [Proof and credit](REVIEW83886080.md) · [Previous report](RESULTS-75497472.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Verify through 125,000 moves | **Seven first, all 16 flexible and a separate rigid case.** The [200-path census](SHORT16.md) isolates the sole loss of an any-lag success. Two primitive length-12 words have identical aligned future readings and different rectangle verdicts. |
| 2. Extend the gain-only prefix | **8,388,608 moves from blank.** [Both predicted exits and the three-bit replay](GAIN-EIGHT.md) are verified. The four proposed clocks still need a bridge of 72,280,320 moves. |
| 3. Explain the three interruptions | **All lags, starts, physical columns and copy indices on blank LLRRRLRLRRLLLR.** [All three gaps](GAP726.md) end at residue 713. In the [92-clear case](RETURN92.md), the final 1,387 moves and 38 tile tests reduce both hypotheses to one earlier board equality. |
| 4. Continue the control | **83,886,080 moves from blank.** [Two more exits](MEGA80.md), 218,931 nonzero cells and a join in the terminal frame. The remaining bridge is 18,481,152 moves. |

## Programme priorities

Previous studies · [Last failure](LAST-FAILURE.md) · [Through lag 24,504](FRONTIER24504.md) · [Review](REVIEW24504.md)

Earlier studies · [Final R and LLR](FINAL-R.md) · [Interactive replay](final-r.html) · [Through lag 12,396](FRONTIER12396.md) · [Review](REVIEW12396.md)

Earlier studies · [One right turn](SINGLE-RIGHT.md) · [Through lag 6,668](FRONTIER6668.md) · [16-million control](MEGA16.md) · [Balance](BALANCE.md) · [Review](REVIEW6668.md)

Earlier studies · [Four onsets with drift (2, 2)](THIRTEEN.md) · [Every lag and start](THIRTEEN-ALL.md) · [Through lag 3,884](FRONTIER3884.md) · [8,388,608 moves](MEGA8.md) · [Repacking](REPACK.md) · [Review](REVIEW3884.md)

Earlier studies · [Shared onset at 259](PAIR259.md) · [All intervals](PAIR-ALL.md) · [Corner theorem](CORNER.md) · [Through lag 3,048](FRONTIER3048.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md)

Earlier studies · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Two-million control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **886 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean), [14](Frontier3048.lean), [11](Frontier3884.lean), [7](Frontier6668.lean), [6](Frontier12396.lean), [2](Frontier24504.lean) and [2](Frontier35252.lean) cases give 867 flexible and 19 rigid results. This covers the frontier through lag 35,252. All numerical entrances matched. |
| 4. Extend proofs from blank | **222 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The [next 30 and a rigid example](SHORT30.md) add 31. The [next 16 and a rigid case](SHORT16.md) add 17. The other 601 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 601 open cases and all 886 frontier cases together give the 1,487 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Control80.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| 524,288 | 21 | 11,010,048 |
| 1,048,576 | 7 | 7,340,032 |
| [83,886,080](Mega80.lean) | 1 | 83,886,080 |
| **Total** | **866** | **112,585,263** |

The scheduled walks require **1,675,211,619,350 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **8,388,608 proved moves** extends just the long control. The endpoint is 18,489,355 moves from the proposed entrance. A [separate terminal proof](Mega56Handoff.lean) handles the last 8,203 and compares all 408 queries, leaving an 18,481,152-move join. The schedule measures distance from the continuous prefix. The schedule excludes the separate Seven and gain-only experiments and the complete short paths.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,387 | 6 | 3,393 |
| Lean proof conditional on entrance, numerical entrance matched | 867 | 19 | 886 |
| Survey prediction only in this project | 593 | 8 | 601 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,487 spellings still lacking unconditional blank proofs, 1,478 are primitive. The survey predicts 1,451 flexible and 27 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes both phase comparisons, the control exits and the checkpoint trial. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.


## Review and revised priorities

The [next roster](next-19.csv) is a numerical selection from the [remaining survey predictions](plan_after16.py). Its base-lag column shows no interruptions. The [wider scan](gap-blank.csv) predicts three interruptions on two paths. Both drift by (−2, 2), but they appear to lose the rectangle at opposite corners.

| Rule | Periods | Predicted failures, inclusive | Sole field discrepancy in the sweep |
| --- | ---: | ---: | --- |
| `LLLLLRRRLLL` | 3 | 143,517–143,540 | Northeast (−30, 14), phase 1 against blank |
| `LLLLLRRRLLL` | 4 | 143,653–143,676 | Northeast (−32, 18), phase 1 against blank |
| `LLRLRRLLLLLLRL` | 15 | 165,804–165,849 | Southwest (−42, 66), phase 2 against blank |

Run [`python3 -B probe_next19.py`](probe_next19.py) to compare both boards from blank at each of these 94 starts and the six adjacent passing starts. The numerical check tests all forward copies and finds the discrepancy only in copy zero. These are proposed targets for Lean. They do not enter the count of 3,393.

1. **Check the next 18 flexible primitive paths through 175,000 moves.** Start with nine through 150,000 at a cost of 1,227,884 moves. The other nine cost 1,490,104. Check the rigid `LLRRLRRLRLR` separately at 1,637,015.
2. **Advance the gain-only path to 16,777,216 moves.** Test the [six predicted exits](GAIN-EIGHT.md) and use the three-bit replay. Check the early west and south exits, before enlarging the frame again.
3. **Use [copy transfer](GapTypes/Transfer.lean) on a second diagonal orientation.** Prioritise `LLLLLRRRLLL` in the first nine. The scan predicts two 24-start gaps one cycle apart at multipliers 3 and 4 of 136. Test the distinct marks and how the lag changes the corner. Then check the predicted multiplier-15 gap of `LLRLRRLLLLLLRL`. Keep the 32,940,032-move prefix separate until its cost is justified.
4. **Advance the control to 92,274,688 moves.** Reuse the common frame and exact terminal fragment. That would leave 10,092,544 moves to the terminal snapshot.

The original east-frontier certificates and the comparison with Boersma’s separate classical proof remain open interoperability work.
