# Atlas verification programme

1 January 2027 · [Short note](RESULTS-WAITS.md) · [Two snapshots](RESIDUE-COST.md) · [Initial waits](WAITS.md) · [Previous results](RESULTS-FIVE-TEN.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Thirteen short paths | [Seven through 2.75 million, then six through three million](SHORT3000.md). Twelve admit every multiple at the first successful rectangle. At period 224 four peaks force four different cells. |
| 2. Reusable residue test | [Standalone proof](../../docs/VisitResidues.md) and [two blank applications](GROUPED.md), giving exact periods 8 and 36. The [two-cell variant](RESIDUE-COST.md) brings their combined count cost to 20 readings. The [block-length test](../../TurmiteInterop/VisitMass.lean) reduces 39 future comparisons to 22. |
| 3. Include initial waits | [Numerical comparison](WAITS.md) on all 45 walks. Lean proves [exact partial loss](Sample418/Partial.lean) for 272 starts, [preservation](Sample418/Link.lean) at period 224 and the [25-way result](Peak25.lean) conditional on arrival. Both ends of the proposed long replay have been benchmarked. |
| 4. Independent period-172 control | [58,720,256 moves](PILOT-FIFTY-SIX.md) from blank on LLRRRLLLLLLRRLRL. Two exits. The minimum of 559,251 tile slots rises by 1,848 with only two rectangles. Another 41,664,512 moves separate the prefix from the checked suffix. |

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
| 4. Extend proofs from blank | **444 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The [next 30 and a rigid example](SHORT30.md) add 31. The [next 16 and a rigid case](SHORT16.md) add 17. The [next 18 and a rigid case](SHORT18.md) add 19. The [next 19 and a rigid case](SHORT19.md) add 20. The [26 through 350,000](SHORT350.md) and [one targeted return](GAP328.md) add 27. The [25 through 508,349](SHORT508.md) add 25. The [22 through 700,000](SHORT700.md) add 22. The [20 through one million](SHORT-MILLION.md) add 20. The [17 through 1,300,000](SHORT1300.md) add 17. The [next 20](SHORT1600.md) and the [period-124 switch](SwitchJoin.lean) add 21. The [next 17](SHORT2000.md) and [LLRRLLR](GAIN-FINISH.md) add 18. The [next 17](SAMPLE403.md) and the [ten-way study](TEN.md) add 18. The [next 13](SHORT3000.md) and [two grouped counts](GROUPED.md) add 15. The other 379 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 379 open cases and the remaining 885 frontier cases together give the 1,264 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](ScheduleFiftySix.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| [58,720,256](PilotFiftySix.lean) | 1 | 58,720,256 |
| [102,375,435](Mega100.lean) | 1 | 102,375,435 |
| **Total** | **866** | **189,794,618** |

The remaining 865 scheduled walks need **1,675,134,409,995 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other prepared frontier records outside the schedule. The [latest pilot](PilotFiftySix.lean) adds another 8,388,608 moves at index 93. Its terminal segment remains separate. The gain and switch experiments lie outside the schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,608 | 8 | 3,616 |
| Lean proof conditional on entrance, numerical entrance matched | 866 | 19 | 885 |
| Survey prediction only in this project | 373 | 6 | 379 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,264 spellings still lacking unconditional blank proofs, 1,255 are primitive. The survey predicts 1,230 flexible and 25 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes the 418 paths, the 45-word comparison, the five- and ten-way maxima, the corner switch, the ray test, the phase comparisons and both control studies. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.

## Review and revised priorities

1. **Compare the period-232 and period-224 peaks.** Begin with [four proofs through 3.25 million](next-3500000.csv), then three through 3.5 million, 22,478,263 moves in all. At period 232, 84 peak starts are predicted, each with a shared cell but none fixed throughout. Test the effect of changing the drift from (2,2) to (−2,−2) on which edges force the witnesses.
2. **Use the cheaper residue choices from the start.** Verify [the first two proposals](spatial-length18.csv), periods 22,280 and 780. They need 5,381,330 and 5,675,367 replay moves. The new length test leaves just one comparison each. Check whether the reduction in required readings translates to faster verification.
3. **Prove the two ways the last shared cell disappears.** On LLLRLRLRLLRRLLRL at offset 959 the numerical survey finds both equal partners and cells outside the waiting sweep. Establish the 260 predicted losses conditional on the entrance at 42,917,485. Before committing to a full blank replay for the 25-way case, compare checkpoint costs on mature boards and measure throughput with verification included.
4. **Extend the independent control to 67,108,864.** Check the [three predicted exits](PILOT-FIFTY-SIX.md), the proposed 607,375 slots and the 735-slot cost of using three rectangles. Stagger these runs with the short blank proofs.

The next roster is derived by `python3 -B plan_after3000.py /path/to/progress.csv`. The separate rigid row is a cost comparison and is outside the seven.
