# Atlas verification programme

29 December 2026 · [Through lag 1,662](FRONTIER1662.md) · [Three onset times](ELEVEN.md) · [Checkpoint spacing](CROSS.md) · [Long control](MEGA.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **825 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean), [35](Frontier1124.lean), [31](Frontier1296.lean) and [24](Frontier1662.lean) cases give 806 flexible and 19 rigid results. This covers the frontier through lag 1,662. All numerical entrances matched. The remaining 61 are predicted flexible. |
| 4. Extend proofs from blank | **4 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean), [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) and [LLLLLLLLRRR](ELEVEN.md) are proved. The last example verifies separate first times for position, observation and a full rectangle certificate. The 819 others remain open. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 819 open cases and all 886 frontier cases together give the 1,705 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier1662/Schedule.lean) keeps the longest proved blank prefix for each of 805 spellings.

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
| [1,048,576](Mega.lean) | 1 | 1,048,576 |
| **Total** | **805** | **5,237,295** |

These walks require **1,540,363,620,322 more moves** to reach their proposed clocks. The [partition](Frontier1662/Coverage.lean) identifies the first 20 (one flexible and 19 rigid) outside this schedule. The increase of **2,097,152 moves** consists of 1,572,864 for the new 24 and another 524,288 on the control. The timing variants overlap a previously proved segment and contribute no additional moves. The increase in unconditional coverage comes entirely from the separate eleven-letter example.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,173 | 2 | 3,175 |
| Lean proof conditional on entrance, numerical entrance matched | 806 | 19 | 825 |
| Survey prediction only in this project | 868 | 12 | 880 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,705 spellings still lacking unconditional blank proofs, 1,691 are primitive. The survey predicts 1,660 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root. Use new paths. The [offline tracker](tracker.py) includes the two boards at each of three onsets, all 360 new phase thresholds, earlier phase and reuse comparisons and the [timings](CROSS.md). The command also writes annotated CSVs for the latest 24, the preceding 31 and 35, and the earlier translations. Omit `--tracker` for the ledger alone. The script checks eleven sets of numerical receipts against Lean exports. See [reproduction](FRONTIER1662.md#reproduction) for the full simulations.

## Recommended next work

* For priority 3, the next 19 cases through lag 2,060 contain 35,300 period departures. Their clocks total 32,698,782,295 moves. They would bring coverage to 844 of 886 and leave 42.
* For priority 4, test [`LLLLLRRLLRLL`](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L187), period 74. The Atlas reports the onset of positional repetition at 162, pose at 163 and full observations at 187. This is the earliest remaining full onset in this cohort. A preliminary run of the [pinned checker](ELEVEN.md#what-is-reused-from-mcnamara) on the mirror at lag 74 and drift (−1, −1) in its coordinates found the first successful bounding box at 223. Of starts 0 through 222, 124 failed the pose test and 99 failed the overlap test. The checker also accepted McNamara’s [sample at 384](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L3087). Verify these four distinct onset times in Lean with the [rectangle theorem](Eleven/Rectangle.lean). This numerical lead adds no proof to the totals.
* For the long control, test extension to 2,097,152 moves with 512-move checkpoints. Before standardising a spacing, measure the effect of sharing literals across several consecutive proof modules and the memory needed to import them. The [cross-rule timings](CROSS.md) isolate single modules. The comparison supports 256 for speed and 512 where smaller compiled modules matter.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
