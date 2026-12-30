# Atlas verification programme

30 December 2026 · [Short note](RESULTS-75497472.md) · [Proof and credit](REVIEW75497472.md) · [Previous report](RESULTS-67108864.md)

## This round

| Priority | Result |
| --- | --- |
| 1. Verify through 100,000 moves | **11 first, all 30 flexible paths and one separate rigid path.** [Two period-46 rules](SHORT30.md) have the same future readings after alignment but disagree about rectangles for 46 starts. [184 paths](Short30.lean) now have an exact slide census. |
| 2. Extend the gain-only prefix | **4,194,304 moves from blank.** [Seven first exits](GAIN-FOUR.md) and exact frame growth. The proposed four clocks still require a bridge of 76,474,624 moves. |
| 3. Explain the two interruptions | **All starts and multipliers on blank LLLLLRLLLRLRLLR.** [Six marked corners](MARKED196.md) and one shared last obstruction. [General edge laws](GapTypes/Slide.lean) explain an [LLRL gap with a blank corner ray](Marked196/Contrast.lean). The [unequal-drift result](RETURN92.md) is conditional on arrival and exterior marks. |
| 4. Continue the control | **75,497,472 moves from blank.** [Three more exits](MEGA72.md), 204,025 nonzero cells and a verified join in the terminal frame. The remaining bridge is 26,869,760 moves. |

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
| 4. Extend proofs from blank | **205 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. [Two more](FINAL-R.md) have rectangle delays of 21 and zero. [LLRL](LAST-FAILURE.md) has two 152-start gaps and a visit minimum of one. The [62 short proofs](SHORT62.md) add 62 flexible paths. The [next 38](SHORT38.md) and [five powers](LR-POWERS.md) add 43 more. The [next 26 and a rigid word](SHORT26.md) plus [two joint wraps](WRAP-CASES.md) add 29. [25 flexible paths and one rigid path](SHORT25.md) plus the [multiplier-60 return](RETURN60.md) add 27. The [next 30 and a rigid example](SHORT30.md) add 31. The other 618 remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 618 open cases and all 886 frontier cases together give the 1,504 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Control72.lean) keeps the longest proved blank prefix for each of 866 spellings.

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
| [75,497,472](Mega72.lean) | 1 | 75,497,472 |
| **Total** | **866** | **104,196,655** |

The scheduled walks require **1,675,220,007,958 more moves** to reach their proposed clocks. The [partition](Frontier35252/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **8,388,608 proved moves** extends just the long control. The endpoint is 26,877,963 moves from the proposed entrance. A [separate terminal proof](Mega56Handoff.lean) handles the last 8,203 and compares all 408 queries, leaving a 26,869,760-move join. The schedule measures distance from the continuous prefix. The schedule excludes the separate Seven and gain-only experiments and the complete short paths.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,371 | 5 | 3,376 |
| Lean proof conditional on entrance, numerical entrance matched | 867 | 19 | 886 |
| Survey prediction only in this project | 609 | 9 | 618 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,504 spellings still lacking unconditional blank proofs, 1,495 are primitive. The survey predicts 1,467 flexible and 28 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the short proofs and the last two prepared records. It includes both phase comparisons, the control exits and the checkpoint trial. Keep the generated HTML pages and CSV tables together to open the interactive examples. Omit `--tracker` for just the ledger.


## Review and revised priorities

The [next roster](next-17.csv) is a numerical selection from the [remaining survey predictions](plan_after30.py). The first seven include a base-period interruption.

1. **Verify the 16 flexible primitive paths through 125,000 moves.** Start with the seven through 105,000, costing 720,963 moves. The remaining nine cost 1,044,590. Check the next rigid prediction `LRRLRLRLLLRLRLR` separately at 817,855.
2. **Extend the gain-only proof to 8,388,608.** Test the predicted exits at 4,902,580 and 7,530,411 and retain the [masked entrance test](GAIN-FOUR.md).
3. **Use the edge laws on blank `LLRRRLRLRRLLLR` first.** The 102,026-move replay is third in the next roster. The [scan](gap-blank.csv) predicts three interruptions at different multipliers, including 512 failed starts at the base lag. Test which marks and translated copies explain each loss and recovery. For the 92-clear case, develop a certificate for the remote exterior marks alongside the narrow local entrance before launching the full prefix.
4. **Continue the control to 83,886,080.** Reuse the terminal proof and common frame. This would leave 18,481,152 moves to the terminal snapshot.

The original east-frontier certificates and the comparison with Boersma’s separate classical proof remain open interoperability work.
