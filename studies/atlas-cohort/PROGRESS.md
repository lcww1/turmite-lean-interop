# Atlas verification programme

30 December 2026 · [Final R and LLR](FINAL-R.md) · [Interactive replay](final-r.html) · [Through lag 12,396](FRONTIER12396.md) · [Review](REVIEW12396.md)

## This round

| Work | Result |
| --- | --- |
| 1. Prove the contrast for two primitive words | **Complete.** The [two blank walks](FinalR.lean) agree for 124 turns. The rectangle delays are 21 and 0 for every allowed multiple. [Lag reduction](Corner/Reduction.lean) applies to any translating observation tail from blank. [LLR](FinalR/LLR.lean) loses success at clocks 52–55. [Permanent success](Corner/Permanent.lean) still follows with one common upper bound. |
| 2. Verify six more conditional cases | **Complete through 12,396.** [Six flexible results](FRONTIER12396.md), 54,346 departures, six numerical entrance matches and six prefixes of 524,288 moves. [Four singleton classes](Frontier12396/Residue.lean) at 8,148 lie on lines with 318 or 320 departures. |
| 3. Extend the long walk | **Complete through 25,165,824 moves.** [Six new frame exits](MEGA24.md), 96,135 nonzero cells and a 363 × 350 support box. Reaching the proposed entrance still requires 77,209,611 moves and a final match. |
| 4. Compare checkpoint spacing on that walk | **Complete.** [Two balanced timing sessions](LONG-SPACING.md) on one 16,384-move block. All 36 trials passed. At spacing 1,024 the source shrank 49.75% and median replay memory grew by about 99 MiB. Pilot this across a frame exit. |

## Programme priorities

Previous studies · [One right turn](SINGLE-RIGHT.md) · [Through lag 6,668](FRONTIER6668.md) · [16-million control](MEGA16.md) · [Balance](BALANCE.md) · [Review](REVIEW6668.md)

Earlier studies · [Four onsets with drift (2, 2)](THIRTEEN.md) · [Every lag and start](THIRTEEN-ALL.md) · [Through lag 3,884](FRONTIER3884.md) · [8,388,608 moves](MEGA8.md) · [Repacking](REPACK.md) · [Review](REVIEW3884.md)

Earlier studies · [Shared onset at 259](PAIR259.md) · [All intervals](PAIR-ALL.md) · [Corner theorem](CORNER.md) · [Through lag 3,048](FRONTIER3048.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md)

Earlier studies · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Two-million control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **882 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean), [14](Frontier3048.lean), [11](Frontier3884.lean), [7](Frontier6668.lean) and [6](Frontier12396.lean) cases give 863 flexible and 19 rigid results. This covers the frontier through lag 12,396. All numerical entrances matched. The remaining four are predicted flexible. |
| 4. Extend proofs from blank | **12 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. The 811 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 811 open cases and all 886 frontier cases together give the 1,697 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier12396/Schedule.lean) keeps the longest proved blank prefix for each of 862 spellings.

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
| 524,288 | 17 | 8,912,896 |
| 1,048,576 | 7 | 7,340,032 |
| [25,165,824](Mega24.lean) | 1 | 25,165,824 |
| **Total** | **862** | **51,767,855** |

The scheduled walks require **1,669,640,457,279 more moves** to reach their proposed clocks. The [partition](Frontier12396/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **11,534,336 proved moves** consists of 3,145,728 for the new six and another 8,388,608 for the control. Benchmark replays and the two new complete classifications do not contribute additional prefixes. The LLR counterexample is already in the 3,171.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,181 | 2 | 3,183 |
| Lean proof conditional on entrance, numerical entrance matched | 863 | 19 | 882 |
| Survey prediction only in this project | 803 | 12 | 815 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,697 spellings still lacking unconditional blank proofs, 1,683 are primitive. The survey predicts 1,652 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the new pair and the six conditional results. It includes 90 new phase limits, the two shared openings, all six control exits and a comparison of three spacings. The two new observation clocks are in `segmented_clock`. Omit `--tracker` for the ledger alone.

## Recommended next work

1. **Find the last failed rectangle efficiently.** Replace the coarse unit-speed bound by a cutoff using the last initial phase conflicts in the direction of travel. Prove a finite decision procedure for all starts at a chosen lag. Start with LLR at lags 18 and 36 and the two final-R rules. Test whether successful starts can have more than one gap.
2. **Cover lags 22,096 and 24,504.** The next two require 46,600 period departures and 3,128,626,189 moves to their proposed entrances. Check the apparent loss of all nine alternative phases at 24,504 when counting by line. Keep the initial blank prefixes at 524,288. This would leave lags 33,136 and 35,252.
3. **Continue the nearest scheduled entrance.** Extend the control by 8,388,608 moves to 33,554,432, checking all exits. Another 68,821,003 moves would then remain. Reuse the verified endpoint at 25,165,824.
4. **Pilot 1,024-move intervals across frame changes.** Compare with 512 on the same blocks, including a transfer and a larger board. Check every retained state and measure peak memory at the intended worker count before adopting a new default.

The original east-frontier certificates and the comparison between the literal LR result and Boersma’s separate classical proof remain open interoperability work.
