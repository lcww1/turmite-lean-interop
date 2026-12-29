# How long can two highways share a rectangle?

[First shared certificate](PAIR259.md) · [Lean proof](PairAll.lean) · [Corner lemma](CORNER.md) · [Verification](REVIEW3048.md) · [Progress](PROGRESS.md)

The 78-step and 82-step walks first admit the **same** full rectangle after 259 moves. That box lasts for **51 consecutive starts**, 259 through 309. At 292 a smaller box suffices. At 310 the faster walk requires a new column. Over long intervals the walks separate, and even a rectangle allowed to move with them must grow in both dimensions.

These statements concern fixed coordinates on two separate blank tapes. Each witness is a full [rectangle certificate](Eleven/Rectangle.lean#L12-L23) based on Tim McNamara’s criterion. The tapes need not agree with each other. At 259 the heads agree in position and direction and read different phases.

## The quantifiers

[`pair_times`](PairAll.lean#L52) proves that even after allowing **any positive lag and any drift** the position, pose, turn and observation thresholds and the first rectangle times are exactly those in [the onset table](PAIR259.md). At each start the question is whether some suitable lag and drift work forever from there. A rectangle implies a nonzero drift and a positive lag. For the joint certificate a single panel is chosen for both walks, with the remaining choices independent.

The [turn-period theorem](PairAll.lean#L58) is stronger. For any positive *q* the 78-step walk repeats its turns from *T* with lag *q* exactly when *T* ≥ 195 and 78 divides *q*. For the 82-step walk the conditions are *T* ≥ 191 and 82 divides *q*. This uses a [geometric equivalence](CORNER.md#a-related-theorem-for-turn-sequences) between repeating turns and translating poses. Neither result requires equal phases whenever the turns coincide.

## The smallest shared box for any closed interval

Choose integers 0 ≤ *a* ≤ *b*. Require **one fixed panel** to certify both walks at every start from 259 + *a* through 259 + *b*, inclusive. The [exact interval theorem](PairAll.lean#L177) gives its four edges, with integer endpoints included.

| Edge | Coordinate | Departure that forces it |
| --- | --- | --- |
| West | 2 + ⌊*a* / 82⌋ | Slow walk, offset 81 |
| South | −1 + ⌊(*a* + 49) / 82⌋ | Slow walk, offset 32 |
| East | 5 + ⌊(*b* + 27) / 78⌋ | Fast walk, offset 50 |
| North | 5 + ⌊(*b* + 22) / 78⌋ | Fast walk, offset 55 |

The offsets refer to blocks starting at 259 plus a whole number of that walk’s periods. The corresponding integer block indices are the floor expressions in the table. Lean stores a panel by its west and south coordinates and its **sizes**, so add one to each difference of inclusive endpoints.

* **Lower bound.** A candidate for either rule must have lag at least its reference period. The [edge witnesses](PairAll.lean#L152) therefore occur within its departure window, even if the candidate uses another lag. The first and last starts alone force every cell of the stated panel. The lower bound allows separate lags and drift vectors for each rule at each start.
* **Upper bound.** Use the original periods and drift (1,1). The two [finite profiles](PairAll.lean#L94) locate the relevant last visits to low edges and first visits to high edges. Propagation proves the bounds for each departure in every later window. Start with a sufficiently enlarged common rectangle and [crop it](Corner/Restrict.lean) to the stated panel. The proof of blankness ahead is essential. A bounding box of departures on its own would give only a necessary condition.

The slow walk sets the low edges in this formula. At the special starts in [`sharp_interval`](Pair259.lean#L62) the fast walk alone also forces them. Taking *a* = 0 and *b* = 78*n* recovers that result. Taking *a* = *b* proves [the exact moving minimum](PairAll.lean#L204).

| Starts to cover | Smallest shared panel | Size | Area |
| --- | --- | --- | ---: |
| 259 only | [2,5] × [−1,5] | 4 × 7 | 28 |
| 259–309 | [2,5] × [−1,5] | 4 × 7 | 28 |
| 292–309 | [2,5] × [0,5] | 4 × 6 | 24 |
| 310 only | [2,6] × [0,5] | 5 × 6 | 30 |
| 259–310 | [2,6] × [−1,5] | 5 × 7 | 35 |
| 3,457 only | [41,46] × [38,46] | 6 × 9 | 54 |

[`tight_iff`](PairAll.lean#L235) proves the original 4 × 7 panel works exactly at starts 259–309. This is a statement about that panel at those coordinates. The minimum size can decrease from one start to the next.

## The cost of different velocities

The least common multiple of 78 and 82 is 3,198. After 3,198*n* moves from 259 the fast walk has translated by (41*n*,41*n*) and the slow walk by (39*n*,39*n*). [`synchronized`](PairAll.lean#L221) gives the least shared rectangle at that instant, of size **(4 + 2*n*) × (7 + 2*n*)**. Its southwest corner is (2 + 39*n*, −1 + 39*n*).

More generally [`diverges`](PairAll.lean#L213) shows that for every natural *M*, at every start at least 259 + 1,599*M*, **both** dimensions of **any** common certificate are at least *M*. The factor 1,599 comes from the velocity difference 1/78 − 1/82. Each individual walk still has a 5 × 8 certificate at every start from 259. It is the demand for shared coordinates that makes the bound grow.

## Reuse

Run `python3 -B verify_pair_all.py --fresh` in `studies/atlas-cohort`. The independent finite comparison uses the full departure sets of both walks. It checks two alignment cycles including the final boundary and 136 closed intervals. The proofs quantify over all later times.

```lean
import PairAll

open AtlasFrontier.Pair
#check pair_times
#check turn_lags
#check three_conflicts
#check exact_interval
#check smallest
#check tight_iff
#check synchronized
#check diverges

example : (hull 33).width = 4 ∧ (hull 33).height = 6 := by decide
example : (span 0 51).width = 5 ∧ (span 0 51).height = 7 := by decide
```

See [the sources and prior reports](PAIR259.md#flexibility-and-previous-reports) for the volunteer trajectories, Atlas onsets, McNamara’s criterion and his sampled mirror certificates. No literature priority claim is intended.
