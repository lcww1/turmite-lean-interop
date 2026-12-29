# Atlas verification programme

29 December 2026 · [New results](SHORT.md) · [Prefix census](README.md) · [First frontier study](FRONTIER.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Progress | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact visit counts](../../TurmiteInterop/VisitCount.lean) and [grouped minimum check](../../TurmiteInterop/GroupedVisits.lean). Two paths with minimum two exhibit opposite outcomes. |
| 2. Verify the prefix cohort and totals | **3,171 of 3,171 from blank** | [86 openings](Cohort/History/Atlas.lean) and [13 power projections](Cohort/Projections.lean) yield [3,148 primitive spellings and 23 proper powers](Cohort/Totals.lean), all flexible. [99 trace keys](Cohort/Traces.lean) occur, 98 among primitive words. |
| 3. Verify conditional propagation | **146 of 886 conditional** | [Earlier 20](Frontier.lean) plus [126 flexible rules](ShortFrontier.lean) give 127 flexible and 19 rigid conditional classifications. Each has a numerical entrance replay. Lean also checks the first 256 physical moves for each new rule. The remaining 740 are predicted flexible. |
| 4. Extend proofs from blank | **3 of 823 from blank** | The [rigid control](Cohort/Control.lean), [LR](Segmented/LR.lean) and [LLLLLLRRLRL](Segmented/LLLLLLRRLRL.lean) are proved. The last two use the [segmented verifier](../../docs/SegmentedReplay.md). 820 other records remain. |

## Accounting by literal spelling

| Status on the blank path | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| Unconditional Lean proof | 3,172 | 2 | 3,174 |
| Lean proof conditional on entrance, numerical entrance matched | 127 | 19 | 146 |
| Survey prediction only in this project | 1,548 | 12 | 1,560 |
| **Illustrated survey** | **4,847** | **33** | **4,880** |

The categories are disjoint. Of the 1,706 spellings still lacking unconditional blank proofs, 1,692 are primitive. The survey predicts 1,661 flexible and 31 rigid among those primitive spellings. [Survey membership](../primitive-highways/survey/) and sums across the separate studies are checked computationally. The study-specific Lean censuses have their own explicit lists.

## Recommended next work

* For priority 3, the next 171 candidates through lag 256 cover 38,692 departures. Use the same source checks and keep each entrance explicit.
* For priority 4, prototype variable-size local frames or a sparse tape before scaling to hundred-million-step transients. Measure proof size, kernel replay time and peak memory. Validate the implementation against both complete segmented examples.
* Preserve the remaining open work on the original east-frontier certificates. The classical LR result here uses the literal walker directly. A comparison with Boersma's separate classical proof remains useful for interoperability.
