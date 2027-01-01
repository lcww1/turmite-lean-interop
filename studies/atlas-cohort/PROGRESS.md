# Atlas verification programme

1 January 2027 · [Short note](RESULTS-FIVE.md) · [Proof and credit](FIVE.md) · [Previous results](RESULTS-SWITCH56.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Short primitive paths | **Seven pilots and ten more through two million moves.** [385 paths](SHORT2000.md) with 82 immediate passes. No member of this sample exhibits three strict spatial period reductions. Of the 92 cases surviving the arithmetic test for three spatial reductions, 28 exclusions hold from blank, 41 assume an entrance and 23 retain other hypotheses. |
| 2. LLRRLLR | **Complete from blank.** Two [verified approaches](GAIN-FINISH.md) join the final proof. The 37 probes record 194 further departures, exceeding the earlier lower bound by six. |
| 3. Simultaneous interruptions | **Five is the exact maximum for LRLRRLRRLRRLRLL.** [32 starts](Five.lean), a unique shared witness and [4,342 disagreements](Five/Census.lean). The [wider survey](SHARED.md) remains numerical. This word already counted as a blank proof. |
| 4. Independent control | **41,943,040 moves from blank on the period-172 pilot.** [Five crossings](PILOT-FORTY.md). Six rectangles require at least 432,978 tile slots over 512 endpoints. Restricting the choice to five costs another 108. The entrance is still conditional. |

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
| 3. Verify conditional propagation | **886 of 886 prepared, one also proved from blank** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean), [14](Frontier3048.lean), [11](Frontier3884.lean), [7](Frontier6668.lean), [6](Frontier12396.lean), [2](Frontier24504.lean) and [2](Frontier35252.lean) cases give 867 flexible and 19 rigid results. This covers the frontier through lag 35,252. All numerical entrances matched. |
| 4. Extend proofs from blank | **411 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The [next 30 and a rigid example](SHORT30.md) add 31. The [next 16 and a rigid case](SHORT16.md) add 17. The [next 18 and a rigid case](SHORT18.md) add 19. The [next 19 and a rigid case](SHORT19.md) add 20. The [26 through 350,000](SHORT350.md) and [one targeted return](GAP328.md) add 27. The [25 through 508,349](SHORT508.md) add 25. The [22 through 700,000](SHORT700.md) add 22. The [20 through one million](SHORT-MILLION.md) add 20. The [17 through 1,300,000](SHORT1300.md) add 17. The [next 20](SHORT1600.md) and the [period-124 switch](SwitchJoin.lean) add 21. The [next 17](SHORT2000.md) and [LLRRLLR](GAIN-FINISH.md) add 18. The other 412 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 412 open cases and the remaining 885 frontier cases together give the 1,297 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](ScheduleForty.lean) keeps the longest proved blank prefix for each of 866 spellings.

| Moves per prefix | Rules | Moves proved |
| ---: | ---: | ---: |
| 256 | 294 | 75,264 |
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
| [41,943,040](PilotForty.lean) | 1 | 41,943,040 |
| [102,375,435](Mega100.lean) | 1 | 102,375,435 |
| **Total** | **866** | **173,017,402** |

The remaining 865 scheduled walks need **1,675,151,187,211 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other prepared frontier records outside the schedule. The [latest pilot](PilotThirtyTwo.lean) adds another 8,388,608 moves at index 93. Its terminal segment remains separate. The gain and switch experiments lie outside the schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,575 | 8 | 3,583 |
| Lean proof conditional on entrance, numerical entrance matched | 866 | 19 | 885 |
| Survey prediction only in this project | 406 | 6 | 412 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,297 spellings still lacking unconditional blank proofs, 1,288 are primitive. The survey predicts 1,263 flexible and 25 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes the 385 paths, the five-way maximum, the corner switch, the ray test, the phase comparisons and both control studies. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.

## Review and revised priorities

1. **Start the [17 candidates through 2,500,000 moves](next-2500000.csv) with the first nine.** Benchmark a split traversal of the 790,488-step period of `LLRLRRLLRLLLLLL` before scaling the existing box checks. In the second group test both forecast gaps on `LLRLRLLLLRLRLR`.
2. **Use the freed long replay capacity for `LLRRRLLRLRLLLRR`.** Reach 9,620,165 from blank and join the period-172 certificate for drift (2, 2). This is a different word from the period-172 control with drift (2, −2).
3. **Prioritise the [three equal windows](SHARED.md#three-equal-windows) on that same walk.** Prove why the same three multipliers first lack a common witness and then share two successive marks. Check the predicted maximum of ten and the intersection across all 780 tests. This compares two behaviours on one walk before committing to the 81,813,319-move case with a predicted peak of 25.
4. **Extend the [independent pilot](PILOT-FORTY.md) to 50,331,648.** Test all five forecast crossings, 507,936 tile slots and the predicted 31-slot penalty at a single endpoint when only five rectangles are available.

The original east-frontier certificates and the comparison with Boersma’s separate classical proof remain open interoperability work.
