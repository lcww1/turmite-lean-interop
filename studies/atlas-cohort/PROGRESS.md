# Atlas verification programme

29 December 2026 · [Proof map and reproduction](README.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Status | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact multiplicity and minimum](../../TurmiteInterop/VisitCount.lean) on every cleared block. [LLLRLLLR](Cohort/Families.lean) has minimum two at period 52. The [rigid control](Cohort/Control.lean) also has minimum two at period 196. Both are proved from blank. |
| 2. Verify the prefix cohort and totals | **Complete** | [86 opening certificates](Cohort/History/Atlas.lean) cover 3,158 spellings. [13 power projections](Cohort/Projections.lean) give 3,171 distinct rows. [The census](Cohort/Totals.lean) counts 3,148 primitive words and 23 proper powers, all flexible. [Trace counts](Cohort/Traces.lean) give 99 keys overall and 98 cited by primitive spellings. |
| 3. Verify the conditional propagation cohort | **20 of 886 conditional** | [All 19 predicted rigid cases and one flexible control](FRONTIER.md). Each prepared path is classified unconditionally. A [finite entrance test](Frontier/Windows.lean) couples the same result to the actual blank walk. The 866 remaining rows are predicted flexible. |
| 4. Recover and extend blank-start proofs for other records | **1 of 823 checked here** | The rigid control is the one completed case. For the remaining 822 records, locate the original east-frontier modules, assess the classical LR bridge and measure costs for the largest transients and periods. |

## Accounting

The [illustrated survey](../primitive-highways/survey/) covers 4,880 literal spellings at a fixed revision. The prefix cohort and the separate rigid control give 3,172 unconditional blank classifications, comprising 3,171 flexible and one rigid. Of the other 1,708 spellings, 20 have conditional classifications and independent blank replays. That leaves 866 in priority 3 and 822 in priority 4 without a classification proof here. The 20 are included in the 1,708.

Across all four priorities, 1,694 primitive spellings still lack unconditional blank-start classifications. The survey predicts 1,662 flexible and 32 rigid among them. The correspondence with the external catalogue is checked computationally.

## Next steps

* Start the next batch with the remaining short-period cases. Through lag 196 there are 126 predicted flexible rules. Check each entrance hypothesis separately and report any failed finite witnesses.
* For a proof from blank, develop a checked replay of bounded segments with an exact boundary state. Test that verifier on a short walk with a known answer before attempting the long frontier transients. Only a proof of the actual write bound, pose and required symbols will remove an entrance premise.
