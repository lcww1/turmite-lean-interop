# Atlas verification programme

30 December 2026 · [62 proofs from blank](SHORT62.md) · [Explorer](short62.html) · [Complete frontier](FRONTIER35252.md) · [Gap comparison](GAP-TYPES.md) · [Control](MEGA40.md) · [Review](REVIEW35252.md)

## This round

| Revised priority | Result |
| --- | --- |
| 1. Verify the short spellings from blank | **13 of 13 in the pilot, 62 of 62 in total.** [Lean](Short62.lean) proves all four clocks, exact start sets and flexible classifications. The 136,354 moves yield 31 examples with four distinct times. [The previous departure](Short62/Predecessor.lean) explains 33 initial failures. Thirteen require another conflicting cell. |
| 2. Finish the prepared frontier | **886 of 886.** The [final two](FRONTIER35252.md) supply 68,388 departures and two more 524,288-move prefixes. All 886 numerical entrances match, still conditional in Lean. Grouping by line loses ten offsets at lag 33,136. [Two pairs](Frontier35252/Cyclic.lean) change classification under rotation of the literal spelling. |
| 3. Compare the gap mechanisms | **Three conditional comparisons complete.** [Unequal, Four and Seven](GAP-TYPES.md) distinguish two threshold rises from one rise generating many gaps. With extra tape information the exact schedules cover every multiple, including gaps returning at 40 and 41 after 32 gapless multipliers. [Seven](GapTypes.lean) now has 16,384 blank moves proved separately. |
| 4. Advance the nearest scheduled entrance | **41,943,040 moves.** [Four frame exits](MEGA40.md), 135,589 nonzero cells, 60,432,395 moves still to prove. [ReplayCut](../../TurmiteInterop/ReplayCut.lean) allows cuts within a checkpoint interval. Matched split trials compare adaptive intervals with 512 and 1,024. |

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
| 4. Extend proofs from blank | **75 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The 748 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 748 open cases and all 886 frontier cases together give the 1,634 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier35252/Schedule.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| [41,943,040](Mega40.lean) | 1 | 41,943,040 |
| **Total** | **866** | **70,642,223** |

The scheduled walks require **1,675,253,562,390 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **9,437,184 proved moves** consists of 1,048,576 for the new pair and another 8,388,608 for the control. The benchmark replays concern earlier moves. The separate 16,384 moves for Seven and the 62 complete paths lie outside the frontier schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,244 | 2 | 3,246 |
| Lean proof conditional on entrance, numerical entrance matched | 867 | 19 | 886 |
| Survey prediction only in this project | 736 | 12 | 748 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,634 spellings still lacking unconditional blank proofs, 1,620 are primitive. The survey predicts 1,589 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the two new conditional records. It includes both phase comparisons, the control exits and the checkpoint trial. Keep `short62.html` and `last-failure.html` beside the tracker to open the interactive examples. Omit `--tracker` for just the ledger.


## Review and revised priorities

The frontier target is complete for prepared entrances. The new sample proves 62 blank classifications for much less replay than the nearest remaining frontier entrance. It is selected by cost and has no interruptions, so it cannot estimate the prevalence of gaps. The three multiple-gap studies supply new timing theorems but do not establish their visit classifications from blank. The ledger therefore keeps their survey status.

1. **Continue the short proofs in two stages.** [Numerical screening](plan_next.py) finds another 22 primitive flexible candidates through *T + p ≤ 10,000* requiring 151,584 moves. Then take the 16 further primitive cases through 15,000. Check the exterior bound and seek the first example with more than one unit of slack against the general bound.
2. **Study repeated LR as one family.** The remaining five through 15,000 are powers two through six of LR. All five predict observation onset 10,077 and the same 28 failures at 10,153–10,180. Reuse the existing LR path and power transfer. Check read phases and rectangle conflicts separately, since a shared turn sequence cannot settle either.
3. **Reduce the extra hypothesis for large lags.** Seek an exact criterion for which off-path marks must be supplied in addition to the local entrance. Start with the cell at (81, −323) for Four. Determine whether a late return of gaps can be arbitrarily delayed. The primitive blank unbounded-gap question is still open.
4. **Continue one long control to 50,331,648 moves.** Keep the 1,024-move default with measured exceptions and test a direct handoff to a real entrance on a shorter example. This leaves 52,043,787 moves on the control. Keep the 75,954,500-move remainder for Seven separate until its proof cost is justified.

The original east-frontier certificates and the comparison with Boersma’s separate classical proof remain open interoperability work.
