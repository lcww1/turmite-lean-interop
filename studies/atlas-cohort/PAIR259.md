# Two primitive rules share a first rectangle at 259

[Lean theorem](Pair259.lean#L71) · [Corner obstruction](CORNER.md) · [Arbitrary lags and later starts](PAIR-ALL.md) · [Four priorities](PROGRESS.md)

**After 259 moves the two ants occupy (2, 3), face east and turn right. One reads phase 9 and the other reads phase 8.** The same 28 cells, [2, 5] × [−1, 5], give each walk its first full rectangle certificate in Tim McNamara’s sense. Each walk has its own tape and period. No earlier start works for either rule, even with freedom to change the period, drift and rectangle.

| Blank rule | Least observational period | Position | Pose | Turn alone | Observation | Full rectangle |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [LLLLLLRRRRR](Pair259/Case78.lean) | 78 | 194 | 195 | 195 | 205 | **259** |
| [LLLLLLRLRLR](Pair259/Case82.lean) | 82 | 190 | 191 | 191 | 209 | **259** |

Start each ant at the origin facing north on a blank plane. Time counts completed moves. Compare the walk at *t* and *t* + *p*, translating the earlier cell one unit east and one north. A pose adds the incoming heading. An observation also includes the phase read before writing. The turn alone records just L or R.

Each column gives an exact threshold. For positions, poses, turns and observations, agreement holds for every *t* ≥ *T* if and only if *T* reaches that threshold. For the [rectangle criterion](Eleven/Rectangle.lean#L12-L23), a full certificate exists at *T* if and only if *T* ≥ 259. The [fixed-period proofs](Pair259/Minimality.lean) use the periods in the table. [Allowing other lags](PairAll.lean) gives the same thresholds.

## Why the first three times differ

Write *A* for the positional onset and *B* for the observational onset. For both rules the ant at *A* − 1 is at (1, −2). One period later, at 271, it is at (2, 1), missing (2, −1). At *A* it faces north at (1, −1) and reads 10, turning right. At 272 it faces south at (2, 0) and reads 2, turning left. Both departures head east. The poses agree after translation from *A* + 1 onward.

The following are **all** unequal reads from pose onset onward. Every pair gives two left turns.

| Period | Earlier time | Later time | Earlier phase | Later phase |
| ---: | ---: | ---: | ---: | ---: |
| 78 | 202 | 280 | 0 | 3 |
| 78 | 204 | 282 | 0 | 1 |
| 82 | 202 | 284 | 0 | 3 |
| 82 | 204 | 286 | 0 | 2 |
| 82 | 208 | 290 | 1 | 3 |

[`Pair.Gap`](Pair259/Lemmas.lean#L39) combines a finite comparison from *A* + 1 to *B* − 1 with a proof of agreement forever from *B*. The [78-step](Pair259/Case78.lean#L61) and [82-step](Pair259/Case82.lean#L62) theorems cover every later pair. At *B* both proofs use 23 active cells of [1, 4] × [−2, 4], selected by mask `0xffeffe4`. The forward rays from the departures suffice to propagate readings on each walk.

## Why both full rectangles wait until 259

Five cells are omitted at *B*. At [exactly three of them](PairAll.lean#L72), (1, −2), (1, −1) and (2, −2), the phase differs from its translated copy one period later. One discrepancy suffices. For each rule **(1, −1) holds 1 at *B* and (2, 0) holds 4 at *B* + *p***. The first site lies one row above the southwest corner of the masked box. If the walk ever returned to that site, the translated walk would read the differing phase, contradicting observation agreement. The discrepancy therefore persists.

| Period | Time *B* | Last departure forcing column 1 | Departure forcing row −1 | Time *B* + *p* |
| ---: | ---: | --- | --- | ---: |
| 78 | 205 | 258 at (1, 3) | 282 at (3, −1) | 283 |
| 82 | 209 | 258 at (1, 3) | 290 at (3, −1) | 291 |

Every candidate starting from *B* through 258 must contain both departures. Its lag is at least *p*, since the eastward displacement per *p* steps is one and every displacement is integral. The rectangle must contain the intersection (1, −1). A valid certificate at 259 contains (2, 0). Propagating the two certificates to a common multiple of their lags would give two different phases at the same place and time. Earlier starts already fail the observation test. These are [two applications](Pair259/Minimality.lean) of the [general corner obstruction](Corner.lean).

At 259 column 1 drops out. [Both certificates](Pair259/Common.lean#L25) cover exactly [2, 5] × [−1, 5]. For the 78-step walk alone the departures at (2, 3), (3, −1) and (5, 5) force all four bounds. [`first_shared`](Pair259.lean#L71) proves the minimum area and containment of this specific rectangle. [`same_pose`](Pair259/Common.lean#L42) checks the two different readings there.

## One box for a whole interval

A single box at fixed coordinates can certify **both** walks at **every** start from 259 through 259 + 78 × *n*, inclusive. For every natural *n*, the smallest such box is

**[2, 5 + *n*] × [−1, 5 + *n*], of area (4 + *n*)(7 + *n*).**

| *n* | Last start | Number of starts | Minimum dimensions | Cells |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 259 | 1 | 4 × 7 | 28 |
| 1 | 337 | 79 | 5 × 8 | 40 |
| 2 | 415 | 157 | 6 × 9 | 54 |

[`sharp_interval`](Pair259.lean#L62) proves both directions.

* **Sufficiency.** At 259 both tapes are blank outside the tight box in the quadrant *x* ≥ 2 and *y* ≥ −1. [`Rectangle.enlarge`](Pair259/Grow.lean#L37) uses this fact to add *n* rows and columns on the north and east sides. [`Rectangle.through`](Pair259/Grow.lean#L68) then shifts the start by up to *n* periods within the fixed box. Since 78 ≤ 82, the whole stated interval works for both.
* **Necessity.** Even if each start and each rule can choose its own lag and drift, the 78-step walk alone forces the bounds at the two endpoints. Departures at 259 and 282 force the west and south limits. At offset 55 in the last block the ant reaches [(5 + *n*, 5 + *n*)](Pair259/Common.lean#L77), forcing the east and north limits.

Thus [some common rectangle exists at each start from 259](Pair259.lean#L21), while [no fixed finite rectangle works for an infinite tail](Pair259.lean#L82). The [general interval theorem](PAIR-ALL.md) gives the exact four edges for any interval, including a single start.

## Flexibility and previous reports

The [first](Pair259/Walk78.lean) and [second](Pair259/Walk82.lean) blank replays certify primitive spellings with minimum late visit counts 1 and 2 respectively. Phase 1 supplies an alternative initial phase in each case. The actual blank walks have least observational periods 78 and 82. Holding the initial pose and **entire position sequence** fixed, `result` supplies other initial tapes with any positive multiple of the respective least period as least observational period, or with no observational highway. Those tapes may have infinite support.

The pinned Atlas entries for [LLLLLLRRRRR](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/11/LLLLLLRRRRR.md) and [LLLLLLRLRLR](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/11/LLLLLLRLRLR.md) already give the periods, drift and first three distinct times. They credit the volunteer Langton’s Ant Project for reports by June 2023, [rule 1,984 and highway 191](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1984&fields=895) and [rule 1,344 and highway 137](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1344&fields=895). The [survey](../primitive-highways/survey/) predicted flexibility.

Tim McNamara’s [rectangle criterion](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25) and [checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py#L87-L124) underlie the fourth threshold. His archive reports successful 28-cell rectangles for the reflected words [RRRRRRLLLLL at 428](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L945) and [RRRRRRLRLRL at 436](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L1161). These are sampled starts *A* + 3 × *p*, with no claim of earliest success. Lean verifies both mirrors (`mcnamara`) and reflects them back (`returned`). McNamara’s south-positive coordinates give drift (−1, −1) on the mirrors. Converting to north-positive gives (−1, 1). Reflecting back gives (1, 1) and the box [4, 7] × [1, 7] at each sampled time.

## Reproduce and reuse

From `studies/atlas-cohort` run

```sh
python3 -B verify_pair259.py --fresh
```

The [audit](verify_pair259.py) checks 125 declarations, replays the proof dependencies, compares 26 snapshots and eight panels against a separate simulation using visit counts, and runs ten negative tests. It checks all nine fields in each survey row and the SHA-256 digests of both one-period Atlas traces ([78 moves](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/traces/LLLLLLRRRRR.csv) and [82 moves](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/traces/LLLLLLRLRLR.csv)). Each masked entrance requires 114 forward comparisons across 50 distinct sites on 23 rays.

For the optional upstream comparison add `--mcnamara /path/to/turmite-autoresearch` with commit `a9dfa4db41fd804621538207b652c955bd8db982` available. The audit checks the archived CSV and Python checker by digest, supplies independently reconstructed snapshots and compares full endpoints. It does not run the Rust snapshot dumper. The following checks use McNamara’s departure boxes. Each failure is counted under the first failed clause, (a) for the endpoint pose or (b) for the overlap.

| Mirror period | Failures of (a) | Failures of (b) | All rejected starts | Accepted starts tested |
| ---: | ---: | ---: | --- | --- |
| 78 | 135 | 124 | 0–258 | 259–336 and 428 |
| 82 | 172 | 87 | 0–258 | 259–340 and 436 |

The Lean proof covers all rectangles and lags.

```lean
import Pair259
open AtlasFrontier
#check Verified.LLLLLLRRRRR.paired_reads
#check Verified.LLLLLLRLRLR.any_rectangle
#check Pair.first_shared
#check Pair.sharp_interval
#check Rectangle.through
```

For the general enlargement and delay results alone, `import Pair259.Grow`. The common finite comparison argument is in `Pair259.Lemmas`.
