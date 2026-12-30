# Atlas verification programme

30 December 2026 · [Research note](RESULTS-67108864.md) · [Checks and credit](REVIEW67108864.md) · [Previous report](RESULTS-58720256.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Test 25 flexible candidates and the second rigid prediction | **10 of 10 first, then all 25, and one rigid.** [Lean](SHORT25.md) identifies the only paired edge change among the 16,888 new slides. The [154-path sample](Sample154.lean) also includes two long walks chosen for a paired wrap and one chosen for gaps. |
| 2. Investigate a gain without a loss on `LLRRLLR` | **Prefix and terminal checks complete.** The [gain and four onsets](GAIN-ONLY.md) require one remaining premise. The first 2,097,152 moves and the final 147 leave 78,571,776 unproved. |
| 3. Prove the gap returns on blank `LLLLLLRRLRRR` | **All lags, displacements and starts.** [Nine marked corners](RETURN60.md) account for all nine gaps at multipliers 24, 26, 32 and 60. Every gap lasts 42 starts. Every multiplier from 61 on first works at 561,105 and remains successful. |
| 4. Extend the long control and reuse its terminal proof | **67,108,864 moves from blank.** The [endpoint](MEGA64.md) has 190,027 nonzero cells. The [bridge equivalence](Mega64.lean) reduces the remaining connection to 35,258,368 moves. |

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
| 4. Extend proofs from blank | **174 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The other 649 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 649 open cases and all 886 frontier cases together give the 1,535 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Control64.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| [67,108,864](Mega64.lean) | 1 | 67,108,864 |
| **Total** | **866** | **95,808,047** |

The scheduled walks require **1,675,228,396,566 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **8,388,608 proved moves** extends just the long control. The endpoint is 35,266,571 moves from the proposed entrance. A [separate terminal proof](Mega56Handoff.lean) handles the last 8,203 and compares all 408 queries, leaving a 35,258,368-move join. The schedule measures distance from the continuous prefix. The schedule excludes the separate Seven and gain-only experiments and the complete short paths.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,341 | 4 | 3,345 |
| Lean proof conditional on entrance, numerical entrance matched | 867 | 19 | 886 |
| Survey prediction only in this project | 639 | 10 | 649 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,535 spellings still lacking unconditional blank proofs, 1,526 are primitive. The survey predicts 1,497 flexible and 29 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes both phase comparisons, the control exits and the checkpoint trial. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.


## Review and revised priorities

The [next roster](next-31.csv) is a numerical selection from the [remaining survey predictions](plan_after25.py). The proposed ordering keeps the smaller geometry tests ahead of the long replay campaigns.

1. **Verify 30 primitive flexible paths through 100,000 moves.** Start with 11 through 60,000, costing 620,690 moves. The other 19 cost 1,475,757. Check the next rigid prediction `LLLLLRLRRLLRLLR` at 244,902 separately.
2. **Continue the gain-only prefix to 4,194,304.** Preserve the [masked entrance test](GAIN-ONLY.md), test the next frame crossing and keep the conditional result separate until its two proofs connect.
3. **Test the limits of the corner explanation.** Begin with `LLLLLRLLLRLRLLR` in the 30. The numerical schedule predicts gaps of 12 and 334 starts at multipliers three and four. The next base-lag interruption, `LLRRRLRLRRLLLR`, needs 102,026 moves. For the 92-clear-multiplier prediction on `LLLRLLRLRRRLRRLL`, generalise the diagonal solver to drift (−4, −2) before committing to a 32,941,419-move entrance replay. Four’s local tests and Seven’s 75,954,500-move remainder stay separate.
4. **Continue the control to 75,497,472.** Preserve the verified terminal comparison and check another common-frame join. This would leave 26,869,760 moves to its starting state.

The original east-frontier certificates and the comparison with Boersma’s separate classical proof remain open interoperability work.
