# Two ways to lose a rectangle change

[First 22](Short38/Pilot.lean) · [All 38](short38-verified.csv) · [100-case theorem](Short38.lean) · [Interactive replay generator](explore_hundred.py) · [Checks and credit](REVIEW50331648.md)

**Two primitive rules miss the rectangle-run bound by two, for different reasons.** One has two slides on which two edges move together. The other has just one such slide and a further change across the period boundary. The [earlier 62 cases](SHORT62.md) all came within one of the bound.

## What is being counted?

After *t* moves the head is about to turn at its next departure cell. Let *Uᵢ* be the smallest axis-aligned rectangle containing the *p* departures beginning at *T + i*. Here *T* is the first time full observations translate and *p* is the least period. The list *U₀, …, Uₚ₋₁* has *R* maximal runs of equal rectangles. The comparison of *Uₚ₋₁* with *Uₚ* lies just outside the list. Write *W = 1* if these two differ, otherwise *W = 0*.

Sliding one step drops a cell and adds its translate. Count a **paired step** when the dropped cell is outside the new box **and** the added cell is outside the old box. Write *J* for their count across all *p* slides, including the boundary. For displacement *(u,v)*,

**R + W + J = 1 + 2(|u| + |v|).**

The [Lean identity](Short38/Edges.lean) needs only a positive lag and translating positions on the ant walk. On each axis both sides move monotonically in the direction of translation. A unit step can expose at most one new layer on entry and remove at most one on exit. A changed box thus contributes one unit of edge motion plus one more if both happen. Summing to *Uₚ = U₀ + (u,v)* gives the formula. A paired step at the boundary would contribute to **both** terms.

| Rule | Period and drift | Runs | Bound | Boundary | Paired slides, zero-based |
| --- | --- | ---: | ---: | ---: | --- |
| [LLLRRRLLLLRRLLRL](Short38/LLLRRRLLLLRRLLRL.lean) | 680, (−6, 6) | 23 | 25 | 0 | 4 and 362 |
| [LLRRLRLRRLL](Short38/LLRRLRLRRLL.lean) | 46, (1, 1) | 3 | 5 | 1 | 32 |

For the second rule, slide 32 drops (18, 1) and adds (19, 2). The bottom and right edges both move. Slide 45, across the boundary, drops (14, 4) while (15, 5) is already inside the old box. Only the left edge moves. [Lean locates the three paired slides](Short38/Pair.lean) and [proves none occurs at the boundary in these 100 cases](Short38.lean).

## From blank, first 22 and then all 38

The [preselected roster](next-43.csv) splits the remaining short cases at *T + p = 10,000* and 15,000. The five repeated words have a [separate family proof](LR-POWERS.md). Each primitive case has a blank replay, least period, exact visit minimum, least positive alternative phase, and four clock theorems. All are flexible. No entrance hypothesis remains.

| Quantity | First 22 | New 38 including pilot | Combined 100 |
| --- | ---: | ---: | ---: |
| Moves through *T + p* | 151,584 | 356,912 | 493,266 |
| Departures in one period | 12,838 | 29,882 | 49,762 |
| Rectangle runs | 432 | 781 | 1,666 |
| Sum of bounds | 442 | 798 | 1,716 |
| Observation later than pose | 11 | 20 | 59 |
| Rectangle passes immediately at *T* | 4 | 5 | 21 |
| Four distinct clocks | 10 | 18 | 49 |
| Delay longer than *p* | 1 | 1 | 3 |
| Failed starts from *T*, summed | 3,908 | 6,589 | 11,421 |

For these words, positions first translate at *A*, pose and relative turns at *A + 1*, and observations at *T*. The possible positive lags are multiples of *p* with correspondingly scaled drift for the spatial tests. For each start *s*, some lag and drift satisfy Tim McNamara’s translated-cycler rectangle test exactly when *s* reaches the fourth clock. The least lag works at every such start.

* **Longest rectangle delay.** `LLRRRLRRRRLRRRLR` has clocks 6,898, 6,899, 6,899 and 8,655. The delay is 1,756.
* **Longest wait after pose.** `LRLLRLRLRLLLRRRR` has clocks 4,083, 4,084, 4,931 and 4,932. The observation delay is 847.
* **Exactly one period.** `LLRLRLLRRLLLLL` first succeeds at 12,245, exactly 312 moves after 11,933.

These are sample statistics. Of the 100, 52 attain the bound. The other 48 split into 40 with just a boundary change, six with just one paired step, and the two examples above. The aggregate deficit is **41 boundary changes plus nine paired steps**.

For these 100 only, the boundary changes exactly when the box at *T* excludes the previous departure. The [general implication](Short38/Balance.lean) runs from exclusion to change. Seven interior cases require a [separate last-box comparison](Short38/Inside.lean). The [wider numerical test](REVIEW50331648.md) finds a candidate against the converse and two paired boundary steps.

## Reuse

Inside `studies/atlas-cohort`, run `lake build Short38.LLRRRLRRRRLRRRLR Short62.Spectrum` to use one complete result independently of the census.

```lean
import Short38.LLRRRLRRRRLRRRLR
import Short62.Spectrum
open AtlasFrontier.Short38 AtlasFrontier.LastFailure

example (s : Nat) :
    (∃ q d, Good LLRRRLRRRRLRRRLR.band.word s q d) ↔ 8655 ≤ s :=
  LLRRRLRRRRLRRRLR.proved.any_rectangle s
```

For the geometric theorem alone, build `Short38.Edges`. For the proof-carrying records use `Short38`.

```lean
import Short38
open AtlasFrontier
#check LastFailure.Edges.accounting
#check Short38.windows
#check Short38.breakdown
#check Short38.interior
#check Short38.deficits
```
