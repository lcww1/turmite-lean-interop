# Atlas verification programme

29 December 2026 · [Proof map and reproduction](README.md) · [Earlier classification programme](../primitive-highways/PROGRESS.md)

| Priority | Status | Evidence and remaining work |
| --- | --- | --- |
| 1. Formalise the visit-count theorem | **Complete** | [Exact multiplicity and minimum](../../TurmiteInterop/VisitCount.lean) on every cleared block. [LLLRLLLR](Cohort/Families.lean) has minimum two at period 52. The [rigid control](Cohort/Control.lean) also has minimum two at period 196. Both are proved from blank. |
| 2. Verify the prefix cohort and totals | **Complete** | [86 opening certificates](Cohort/History/Atlas.lean) cover 3,158 spellings. [13 power projections](Cohort/Projections.lean) give 3,171 distinct rows. [The census](Cohort/Totals.lean) counts 3,148 primitive words and 23 proper powers, all flexible. [Trace counts](Cohort/Traces.lean) give 99 keys overall and 98 cited by primitive spellings. |
| 3. Verify the conditional propagation cohort | **Open** | 886 primitive rows, predicted 867 flexible and 19 rigid. Start by porting one example of each. Preserve the measured entrance as a hypothesis until the actual blank trajectory is verified. Prove leastness separately. |
| 4. Recover and extend blank-start proofs for other records | **1 of 823 checked here** | The rigid control is the one completed case. For the remaining 822 records, locate the original east-frontier modules, assess the classical LR bridge and measure costs for the largest transients and periods. |

## Accounting

The [illustrated survey](../primitive-highways/survey/) covers 4,880 literal spellings at a fixed revision. The two completed priorities give 3,171 flexible cases plus one rigid control. This leaves 1,708 spellings outside the current formal results. The remaining 1,694 primitive spellings are predicted to include 1,662 flexible and 32 rigid cases. The corresponding predictions and the crosswalk to the external catalogue are computational.

The next useful pair for priority 3 is [LLRRLLRLLLLR](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases/LLRRLLRLLLLR.lean) and [LLLRLLRRRLRR](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases/LLLRLLRRRLRR.lean). Their predicted outcomes differ. See the [entrance conditions](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/FRONTIER.md).
