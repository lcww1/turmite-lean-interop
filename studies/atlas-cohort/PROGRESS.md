# Atlas verification programme

30 December 2026 · [The last failed rectangle](LAST-FAILURE.md) · [Explorer](last-failure.html) · [Through 24,504](FRONTIER24504.md) · [Review](REVIEW24504.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Compute the last failure and investigate multiple gaps | **Complete.** [Lean](LastFailure.lean) decides every start on a given translating tail and [counts gaps](LastFailure/Gaps.lean) using one period of thresholds. [Blank LLRL](LastFailure/Classification.lean) has two gaps even allowing arbitrary lags. [Seeded LLR](LastFailure/Many.lean) has arbitrarily many at lag 18. A [sharp bound](LastFailure/Complexity.lean) limits the number of different box runs. The [numerical scan](gap-scan.csv) reaches seven gaps. [Lean verifies all seven](LastFailure/Seven.lean) conditional on one entrance. |
| 2. Verify the two panels through 24,504 | **Complete for the conditional target.** [Two flexible paths](FRONTIER24504.md), 46,600 departures, both numerical entrances matched and two Lean prefixes of 524,288 moves. At lag 24,504 the line minimum of 24 loses all nine alternatives. At 22,096 it preserves all seven. |
| 3. Extend the control by 8,388,608 moves | **Complete through 33,554,432.** [Four frame exits](MEGA32.md), 118,165 nonzero cells and a 401 × 386 support box. The proposed entrance still needs 68,821,003 moves and an entrance check. |
| 4. Compare spacing across an exit | **Complete.** [Four paired trials](EXIT-SPACING.md) over 131,072 moves at nine workers. At 1,024 moves the source shrank 50.86%. No consistent elapsed-time advantage. The transfer and all retained states checked at both spacings. |

## Programme priorities

Previous studies · [Final R and LLR](FINAL-R.md) · [Interactive replay](final-r.html) · [Through lag 12,396](FRONTIER12396.md) · [Review](REVIEW12396.md)

Earlier studies · [One right turn](SINGLE-RIGHT.md) · [Through lag 6,668](FRONTIER6668.md) · [16-million control](MEGA16.md) · [Balance](BALANCE.md) · [Review](REVIEW6668.md)

Earlier studies · [Four onsets with drift (2, 2)](THIRTEEN.md) · [Every lag and start](THIRTEEN-ALL.md) · [Through lag 3,884](FRONTIER3884.md) · [8,388,608 moves](MEGA8.md) · [Repacking](REPACK.md) · [Review](REVIEW3884.md)

Earlier studies · [Shared onset at 259](PAIR259.md) · [All intervals](PAIR-ALL.md) · [Corner theorem](CORNER.md) · [Through lag 3,048](FRONTIER3048.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md)

Earlier studies · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Two-million control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **884 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean), [14](Frontier3048.lean), [11](Frontier3884.lean), [7](Frontier6668.lean), [6](Frontier12396.lean) and [2](Frontier24504.lean) cases give 865 flexible and 19 rigid results. This covers the frontier through lag 24,504. All numerical entrances matched. The remaining two are predicted flexible. |
| 4. Extend proofs from blank | **13 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The 810 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 810 open cases and all 886 frontier cases together give the 1,696 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier24504/Schedule.lean) keeps the longest proved blank prefix for each of 864 spellings.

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
| 524,288 | 19 | 9,961,472 |
| 1,048,576 | 7 | 7,340,032 |
| [33,554,432](Mega32.lean) | 1 | 33,554,432 |
| **Total** | **864** | **61,205,039** |

The scheduled walks require **1,672,759,646,284 more moves** to reach their proposed clocks. The [partition](Frontier24504/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **9,437,184 proved moves** consists of 1,048,576 for the new pair and another 8,388,608 for the control. The benchmark replays concern earlier moves. The complete LLRL result is outside the schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,182 | 2 | 3,184 |
| Lean proof conditional on entrance, numerical entrance matched | 865 | 19 | 884 |
| Survey prediction only in this project | 800 | 12 | 812 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,696 spellings still lacking unconditional blank proofs, 1,682 are primitive. The survey predicts 1,651 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the LLRL result and the two new conditional records. It includes both phase comparisons, the control exits and the checkpoint trial. Keep `last-failure.html` beside the tracker to open the interactive examples. Omit `--tracker` for just the ledger.

## Review and revised priorities

The line calculation is a useful diagnostic but cannot replace grouping by the **full** displacement. All six singleton classes at 24,504 occur on a 30-visit line, separate from the line minimising the coarse count. A larger displacement alone does not predict failure. The lag 22,096 control retains all offsets despite a larger common factor.

The schedule covers only **0.00366%** of the moves to the 864 proposed entrances. Doubling every prefix would produce no complete proofs. The compact solver gives us a better route to new unconditional results. The [shortlist](short-62.csv) selects the remaining non-frontier rows with *T+p ≤ 5,000* from the catalogue. It has **62 primitive spellings**, 136,354 total replay moves, 19,880 period departures and 885 runs of identical boxes against a summed upper bound of 918. Direct numerical checks of both sides of each observation boundary and all departure rays passed. All 62 remain survey-only in this ledger. Run `python3 -B plan_short.py /path/to/progress.csv` in this directory to reproduce the estimate.

1. **Convert short survey rows into complete blank proofs.** Start with the 13 rows with *T+p ≤ 1,000* (10,003 moves). Then cover all 62 using [the verified departure-ray test](LastFailure/Inventory.lean), grouped visits and compressed hulls. Prove the exact least-lag start set as a second output. At lag 558, `LLRRRLRLLRLLLRL` predicts a delay of 403, beside the [previous pair](FINAL-R.md) with delays 21 and zero.
2. **Finish the two remaining frontier panels.** Lags 33,136 and 35,252 require 68,388 departures and 2,503,353,290 numerical moves to the proposed entrances. Check the predicted loss of ten offsets at 33,136. Split the large grouped counts into independently checked pieces to limit peak memory. Keep initial blank prefixes at 524,288.
3. **Compare the multiple-gap mechanisms.** The [seven-gap computation](LastFailure/Seven.lean) already works from a local entrance. Next test `LRLLLRLRRLLLLLR` at lag 928. It predicts two distinct rises of one with unequal gaps of 8 and 538 starts. Compare it with the single rise of four at lag 310 on `LLRLRLRLRLLRLRRL`. Compare the positions of unread marks, the rises in threshold height and which gaps survive changes of lag. First establish the least lags. Test the cost of discharging the seven-gap entrance on an initial block before committing to its 75,970,884-move history. Unboundedness across primitive blank walks at the least observation lag remains open.
4. **Advance just the nearest scheduled entrance, with adaptive checkpoints.** Test a segment with no frame exit and one ending partway through a checkpoint interval. Both are needed for a general continuation. Aim for 41,943,040 moves, leaving 60,432,395. Pilot 1,024 across a different expansion direction with a 512 fallback. Test splitting unusually expensive intervals at 256 before adopting a default. On [one slow block](MEGA32.md#testing-a-slow-interval), a single split brought both kernel replays below 23 seconds from at least 179 seconds. Try this on a fresh sample to avoid selecting for the largest apparent benefit. Measure source, peak memory, build and replay separately. The savings in source justify the pilot. The paired timings alone do not.

The original east-frontier certificates and the comparison between the literal LR result and Boersma’s separate classical proof remain open interoperability work.
