# Atlas verification programme

31 December 2026 · [Short note](RESULTS-SWITCH16.md) · [Proof and credit](REVIEW-SWITCH16.md) · [Previous results](RESULTS-102375435.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Short primitive paths and the next return | **13 pilots, all 26 through 350,000 and a separate period-328 word from blank.** The [264 paths](Sample264.lean) include [a 114 + 8 wait at period 110](SHORT350.md) and [50 passes followed by a gap](GAP328.md). |
| 2. Gain-only prefix | **33,554,432 moves from blank.** [Two new exits and a sharp 90-bit test](GAIN-THIRTY-TWO.md). The pose and partial test require a further 47,114,581 guarded moves. |
| 3. Single-rule switch | **16,777,216 moves from blank and a complete 22-site census.** A further [498,803 moves](SWITCH16.md) settle the exceptional corner’s lifetime. [All 22 losses](Sweep22.lean) are proved, ending at 17,276,158. The terminal 769,736 moves remain conditional. The shorter join still needs 44,311,437 moves. The [count and lifetime theorems](../../docs/ExtremeVisits.md) are library imports. |
| 4. Independent control checks | **Four hosted partitions launched.** The [local timing sample](BRIDGE-COST.md) covers 282 modules and both exits. A standalone first-block proof uses a proposed checkpoint separately proved equal to the historical one. For a different word, [the period-172 proof](Bridge172.lean) locates a sharp clear cut conditional on a checkpoint. |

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
| 4. Extend proofs from blank | **288 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The [next 30 and a rigid example](SHORT30.md) add 31. The [next 16 and a rigid case](SHORT16.md) add 17. The [next 18 and a rigid case](SHORT18.md) add 19. The [next 19 and a rigid case](SHORT19.md) add 20. The [26 through 350,000](SHORT350.md) and [one targeted return](GAP328.md) add 27. The other 535 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 535 open cases and the remaining 885 frontier cases together give the 1,420 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Control100.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| [102,375,435](Mega100.lean) | 1 | 102,375,435 |
| **Total** | **866** | **131,074,618** |

The remaining 865 scheduled walks need **1,675,193,129,995 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other prepared frontier records outside the schedule. The schedule is unchanged. The two long partial experiments and the short blank proofs lie outside this schedule. The period-172 terminal proof does not extend its blank prefix.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,452 | 8 | 3,460 |
| Lean proof conditional on entrance, numerical entrance matched | 866 | 19 | 885 |
| Survey prediction only in this project | 529 | 6 | 535 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,420 spellings still lacking unconditional blank proofs, 1,411 are primitive. The survey predicts 1,386 flexible and 25 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes both phase comparisons, the control exits and the checkpoint trial. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.


## Review and revised priorities

The [new roster](next-508349.csv) follows the [updated planner](plan_after350.py). Its final row is a separate rigid control. Only completed blank classifications enter the unconditional column.

1. **Verify the next 25 flexible primitive paths through 508,349 moves.** Start with 15 through 450,000 (5,879,377 moves), then 10 through 508,349 (4,862,888 moves). All are predicted to have permanent success after the first rectangle. Keep the rigid case at 19,342,293 separate.
2. **Advance LLRRLLR to 41,943,040 moves.** The predicted exit west at 41,914,193 is the first point at which expanding the frame stops guaranteeing the approach guard. Prove the guard directly over the remaining 28,847 moves. Check a short continuation across the next predicted east exit at 42,069,243 if useful.
3. **Prioritise the switch through 25,165,824 moves.** Resume the verified state at 17,276,019, leaving 7,889,805 new moves to this milestone. Measure reductions before adding local midpoints. Certify the new extreme sites at that checkpoint. Test whether any maximum-count site loses its place from a distance before the ant visits it again. The ultimate goal remains the cut at 61,587,456.
4. **Reduce the cost of the aggregate check.** Compare the hosted quarters with a small job for the first checkpoint and both frame exits. Retain the [aggregate proof](Mega100.lean). A pilot of the period-172 blank trajectory should precede committing to its full 100,384,768-move prefix.

The original east-frontier certificates and the comparison with Boersma’s separate classical proof remain open interoperability work.
