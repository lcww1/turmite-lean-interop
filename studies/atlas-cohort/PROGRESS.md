# Atlas verification programme

29 December 2026 · [The LᵏR family](SINGLE-RIGHT.md) · [Interactive comparison](single-right.html) · [Through lag 6,668](FRONTIER6668.md) · [16,777,216 moves](MEGA16.md) · [Balanced replication](BALANCE.md) · [Review](REVIEW6668.md)

## This round

| Work | Result |
| --- | --- |
| 1. Check the literature and prove the family | **Complete.** [One Lean proof](SingleRight.lean) covers every k ≥ 3, all lags and both orientations. The [old phases](SingleRight/Trace.lean) identify the complementary trace blocks. Two new blank-start classifications enter the ledger. |
| 2. Classify seven panels and measure the cost of longer prefixes | **Complete, conditional on entrance.** All seven numerical replays match. The second half of each prefix gives [3,670,016 more moves](FRONTIER6668.md#what-doubling-the-prefixes-buys) at a cost of 21,100,177 Lean source bytes in total. |
| 3. Extend the control at spacing 512 | **Complete to 16,777,216 moves.** Nine new frame exits, 73,577 nonzero cells and [an exact 320 × 312 minimum](Balance/Sixteen.lean) with partial tiles. The proposed entrance remains 85,598,219 moves ahead. |
| 4. Replicate the memory test | **Complete.** The [two balanced sessions](BALANCE.md) favour locally irreducible row functions for joining strips. On the larger transfer this reduced compilation memory from 4,594.5 to 753.9 MiB compared with ordinary strips. Both replayed at 713.0 MiB. |

## Programme priorities

Previous studies · [Four onsets with drift (2, 2)](THIRTEEN.md) · [Every lag and start](THIRTEEN-ALL.md) · [Through lag 3,884](FRONTIER3884.md) · [8,388,608 moves](MEGA8.md) · [Repacking](REPACK.md) · [Review](REVIEW3884.md)

Earlier studies · [Shared onset at 259](PAIR259.md) · [All intervals](PAIR-ALL.md) · [Corner theorem](CORNER.md) · [Through lag 3,048](FRONTIER3048.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md)

Earlier studies · [Four onset times](TWELVE.md) · [Any lag and drift](TWELVE-ALL.md) · [Through lag 2,060](FRONTIER2060.md) · [Two-million control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **876 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean), [24](Frontier1662.lean), [19](Frontier2060.lean), [14](Frontier3048.lean), [11](Frontier3884.lean) and [7](Frontier6668.lean) cases give 857 flexible and 19 rigid results. This covers the frontier through lag 6,668. All numerical entrances matched. The remaining 10 are predicted flexible. |
| 4. Extend proofs from blank | **10 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean), [LLLLLLLLRRR](ELEVEN.md) and [LLLLLRRLLRLL](TWELVE.md) are proved. For the last rule, [no lag or drift](TWELVE-ALL.md) can improve on 162 for position, 163 for pose or turns, 187 for observations and 223 for a full rectangle. The [two additional rules](PAIR259.md) both first pass at 259. Lean proves their [least shared rectangle](PAIR-ALL.md) for any later interval. For [LLLLLLRRRRLRL](Thirteen.lean), the four times are **210, 211, 233 and 291**. A 35-cell rectangle first works at 320. For [L¹⁰R and L¹¹R](SINGLE-RIGHT.md), the full reading starts at 247 and 271 and the first rectangle follows one move later. The 813 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 813 open cases and all 886 frontier cases together give the 1,699 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier6668/Schedule.lean) keeps the longest proved blank prefix for each of 856 spellings.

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
| 524,288 | 11 | 5,767,168 |
| 1,048,576 | 7 | 7,340,032 |
| [16,777,216](Mega16.lean) | 1 | 16,777,216 |
| **Total** | **856** | **40,233,519** |

The scheduled walks require **1,659,355,438,306 more moves** to reach their proposed clocks. The [partition](Frontier6668/Coverage.lean) identifies 20 other proved frontier records outside the schedule. The increase of **15,728,640 proved moves** consists of 7,340,032 for the new seven and another 8,388,608 for the control. The balance trials, half-length comparisons and new blank classifications do not add moves to this schedule.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,179 | 2 | 3,181 |
| Lean proof conditional on entrance, numerical entrance matched | 857 | 19 | 876 |
| Survey prediction only in this project | 811 | 12 | 823 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,699 spellings still lacking unconditional blank proofs, 1,685 are primitive. The survey predicts 1,654 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) opens on the single-right family. Try *k* = 10 or 11, or view the [two tapes](single-right.html). The `family_clock` column records the full observation threshold for the two new exports. The tracker includes 105 new phase limits, both balanced trials and annotated CSVs. Omit `--tracker` for the ledger alone. Fifteen sets of numerical receipts are compared with Lean exports. See [reproduction](FRONTIER6668.md#reproduction) for the simulations.

## Recommended next work

1. **Compare two primitive rules differing by one final R.** A numerical check finds that `LLRRRLRLLRLLLRR` and `LLRRRLRLLRLLLRRR` agree through the first 124 turns. The first has period 326 and drift (7, −7), with full observations at 334 and a first candidate rectangle at 355. The second has period 386 and drift (−7, −7), with both at 275. Check prior work and prove or refute the apparent contrast for arbitrary lags. The two proposed delays are 21 and zero.
2. **Cover the next six conditional cases through lag 12,396.** They have 54,346 departures and 10,296,553,309 moves to their proposed entrances. This would leave four frontier records. Use the [low-frequency check](Frontier6668/Frequency.lean) at lag 8,148 and cap the initial prefixes at 524,288 moves while testing more efficient replay.
3. **Focus long replay on the nearest scheduled entrance.** Extend the control by another 8,388,608 moves to 25,165,824 using the verified 16-million endpoint. Check each new frame exit. A further 77,209,611 moves would then remain.
4. **Measure the cost of checkpoint frequency on the actual long walk.** Compare 512, 1,024 and 2,048 moves on the same already verified interval. Use local irreducibility for joins, and compare source size, compiler memory and kernel time per million moves before extending every prefix.

The original east-frontier certificates and the comparison between the literal LR result and Boersma’s separate classical proof remain open interoperability work.
