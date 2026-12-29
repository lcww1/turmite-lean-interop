# Atlas verification programme

29 December 2026 · [Through lag 1,124](FRONTIER1124.md) · [Benchmark](FREQUENT.md) · [Long control](QUAD.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **770 of 886 conditional** | The [first 20](Frontier.lean), [126](ShortFrontier.lean), [171](Frontier256.lean), [135](Frontier320.lean), [106](Frontier420.lean), [77](Frontier576.lean), [55](Frontier726.lean), [45](Frontier876.lean) and [35](Frontier1124.lean) cases give 751 flexible and 19 rigid results. This covers every frontier spelling through lag 1,124. All numerical entrance tests matched. The other 116 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. The 820 others are still open. The [control](QUAD.md) and [frequency proofs](FREQUENT.md) develop tools shared with priority 3. |

Priority 4 covers the 823 spellings outside both the 3,171-row prefix cohort and the 886-row frontier. Its 820 open cases and all 886 frontier cases together give the 1,706 spellings still awaiting an unconditional proof.

## Verified progress toward frontier entrances

The [Lean schedule](Frontier1124/Schedule.lean) keeps the longest proved blank prefix for each of 750 spellings.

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
| [262,144](Quad.lean) | 1 | 262,144 |
| **Total** | **750** | **1,862,191** |

These walks require **1,432,510,419,406 more moves** to reach their proposed clocks. The [partition](Frontier1124/Coverage.lean) identifies the original 20 (one flexible and 19 rigid) with no prefix on this schedule. The increase of **724,992 moves** consists of 573,440 for the new 35, another 131,072 on the control and 20,480 from replacing four shorter prefixes using the [frequency proofs](FREQUENT.md). Each spelling contributes once. Partial walks leave the unconditional total unchanged.

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 751 | 19 | 770 |
| Survey prediction only in this project | 924 | 12 | 936 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

Run `python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer` from the repository root for the full ledger, a [filterable offline tracker](tracker.py) and the new 35-row CSV with source links and 68-row translation log. The tracker displays the [six-rule benchmark](FREQUENT.md) and [longer comparison](LONGTIMING.md) alongside the frame crossing and an adjustable search cutoff. Use a new output file and a new viewer directory. Omit `--tracker` for just the ledger. It checks the disjoint exports against the pinned survey, verifies numerical receipt summaries against all nine frontier exports and checks this breakdown by status. This command does not simulate the blank walks. See the [study report](FRONTIER1124.md#reproduction) for numerical replay commands.

## Recommended next work

* For priority 3, the next 31 cases through lag 1,296 contain 36,066 period departures. Their proposed clocks sum to 56,169,233,824 moves. Completing them would bring the frontier to 801 of 886 and leave 85.
* Extend the control to 524,288 moves. Use direct replay as the baseline. Compare the time and bytes per verified move at several checkpoint spacings on the same walk. The control contributes to priority 3. The 820 open cases under priority 4 still need their own blank proofs.
* Preserve the open work on the original east-frontier certificates. Comparing the literal LR result with Boersma’s separate classical proof remains useful for interoperability.
