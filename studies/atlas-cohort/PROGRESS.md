# Atlas verification programme

1 January 2027 · [Short note](RESULTS-COVERS.md) · [Cover classification](LOSS1662.md) · [Checkpoint](LOSS-PILOT.md) · [Previous results](RESULTS-LOSS.md)

The ledger tracks the [4,880 illustrated spellings at Atlas revision 538579e](../primitive-highways/survey/). Later additions to the live Atlas lie outside this cohort.

## This round

| Priority | Result |
| --- | --- |
| 1. Eight short walks | [Three then five from blank](SHORT4000.md) through four million. The four one-move waits fall into three patterns. Multiplier 8 at period 1,962 loses success twice for 938 starts each. |
| 2. Next two residue tests | [South and west](NEXT-LENGTH.md) from blank. Six and five cells are optimal when covering whole comparison hulls. These and the eight short proofs give [437 detailed walks](Sample437.lean). |
| 3. All remaining losses | [Conditional proof](LOSS1662.md) of the remaining 1,302 and all 1,662 on LRLRLRRLRRRLLRL. At 240 starts both singles and inclusion-minimal pairs work. The separate [blank pilot](LOSS-PILOT.md) reaches 1,048,576 moves. |
| 4. Independent period-172 control | [75,497,472 moves](PILOT-SEVENTY-TWO.md) from blank. Three exits, 637,721 slots at block ends and 2,124 extra slots with just three rectangles. |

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
| 4. Extend proofs from blank | **463 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The [next 30 and a rigid example](SHORT30.md) add 31. The [next 16 and a rigid case](SHORT16.md) add 17. The [next 18 and a rigid case](SHORT18.md) add 19. The [next 19 and a rigid case](SHORT19.md) add 20. The [26 through 350,000](SHORT350.md) and [one targeted return](GAP328.md) add 27. The [25 through 508,349](SHORT508.md) add 25. The [22 through 700,000](SHORT700.md) add 22. The [20 through one million](SHORT-MILLION.md) add 20. The [17 through 1,300,000](SHORT1300.md) add 17. The [next 20](SHORT1600.md) and the [period-124 switch](SwitchJoin.lean) add 21. The [next 17](SHORT2000.md) and [LLRRLLR](GAIN-FINISH.md) add 18. The [next 17](SAMPLE403.md) and the [ten-way study](TEN.md) add 18. The [next 13](SHORT3000.md) and [two grouped counts](GROUPED.md) add 15. The [next seven](SHORT3500.md) and [two length tests](BY-LENGTH.md) add nine. The [next eight](SHORT4000.md) and [two residue minima](NEXT-LENGTH.md) add ten. The other 360 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 360 open cases and the remaining 885 frontier cases together give the 1,245 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](ScheduleSeventyTwo.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| [75,497,472](PilotSeventyTwo.lean) | 1 | 75,497,472 |
| [102,375,435](Mega100.lean) | 1 | 102,375,435 |
| **Total** | **866** | **206,571,834** |

The remaining 865 scheduled walks need **1,675,117,632,779 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other prepared frontier records outside the schedule. The [latest pilot](PilotSeventyTwo.lean) adds another 8,388,608 moves at index 93. Its terminal segment remains separate. The gain and switch experiments lie outside the schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,627 | 8 | 3,635 |
| Lean proof conditional on entrance, numerical entrance matched | 866 | 19 | 885 |
| Survey prediction only in this project | 354 | 6 | 360 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,245 spellings still lacking unconditional blank proofs, 1,236 are primitive. The survey predicts 1,211 flexible and 25 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes the 437 paths, the 1,662-loss explorer, the 45-word comparison, the five- and ten-way maxima, the corner switch, the ray test, the phase comparisons and both control studies. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.

## Review and revised priorities

1. **Investigate the 160-start interruption on LLLRLLRLRRRRRLR.** Start with [six short walks through 4.25 million](next-4500000.csv), then five through 4.5 million. The numerical period-208 case passes at the observation onset and fails again at offsets 48 through 207 inclusive. Test which multiples fail and when. The 11 replays cost 46,571,415 moves in total.
2. **Test a wide period using two cells.** First verify lag 6,264 with four cells and then lag 63,500 with two. The [length proposals](spatial-length18.csv) and [replay costs](spatial-cost18.csv) suggest 10,111,121 and 18,420,936 moves. Compare full-hull and singleton-assisted costs with the new lower bounds.
3. **Extend the period-264 blank proof and reuse the cover checker.** Start with 4,194,304 moves on LLLRLRLRLLRRLLRL using smaller batches of interface boards. Apply the [two-sided certificate](GapBlank/Covers.lean) to the other loss walks to distinguish singletons from alternative pairs. Retain explicit entrance assumptions until the bridges close.
4. **Continue the period-172 control to 83,886,080.** Check the [two forecast exits](PILOT-SEVENTY-TWO.md), the 697,413-slot optimum and the 6,919-slot premium for two rectangles. Stagger large replays with the other proofs.

Generate the next roster with `python3 -B plan_after4000.py /path/to/progress.csv`. In its failure column both endpoints are inclusive. The rigid comparison is separate.
