# Why the fourth onset is 291

[Walk and attribution](THIRTEEN.md) · [All lags](Thirteen/Onsets.lean) · [Sharp rectangles](Thirteen/Geometry.lean) · [Main theorems](Thirteen.lean) · [Verification](verify_thirteen_all.py)

For the blank walk of **LLLLLLRRRRLRL**, allowing a different period and displacement for each test gives the same four answers as fixing the Atlas period.

| Required from time *T* onward | Necessary and sufficient condition | Positive lags |
| --- | --- | --- |
| Translated positions | *T* ≥ 210 | 180, 360, … |
| Translated positions and matching incoming headings | *T* ≥ 211 | 180, 360, … |
| Matching relative turns alone | *T* ≥ 211 | 180, 360, … |
| Translated positions, matching headings and matching pre-write phases | *T* ≥ 233 | 180, 360, … |
| Existence of a full rectangle certificate at *T* | *T* ≥ 291 | 180, 360, … |

At lag 180*m* the displacement must be (2*m*, 2*m*) wherever displacement is part of the test. The last row permits a different rectangle for each start. The single time 211 covers two tests. This equivalence for turns uses the [nonzero velocity theorem](Corner/Turns.lean).

## Why no other period helps

1. The [finite comparison](Corner/Gap.lean) takes the two adjacent failures, a list of mismatching reads and the beginning of an infinite observational tail. It works for arbitrary drift. [The shared-onset pair](Pair259/Lemmas.lean) now uses the same proof.
2. On a common tail, 180 applications of a candidate lag *q* with displacement *v* and *q* applications of the known lag 180 give the same position. Hence 180*v* = (2*q*, 2*q*). This leaves multiples of 90. [Translation on a tail](Thirteen/Onsets.lean) moves any eventual identity back to any time on a known translating tail by advancing and cancelling whole blocks.
3. For *q* = 180*k* + 90, apply that identity at 233 and cancel *k* blocks. The predicted position at 323 would be (4, −1). The certified position is (2, 1). This excludes every odd multiple of 90, including translations claimed only at a very late start.
4. Independently, even the weaker bound of 90 places the two forcing departures at 290 and 302 in every candidate block starting from 233 through 290. The phase disagreement at (1, −1) persists. The [projected corner theorem](CORNER.md) rules out the whole interval, including larger rectangles. An earlier rectangle would imply an earlier observational tail. For the converse, the tight rectangle at 291 and the argument below suffice.

The finite checker of Tim McNamara and the previous records for this path are described in [the comparison](THIRTEEN.md#attribution-and-checks). The rectangle threshold refers to this certificate criterion. The observational highway itself already starts at 233.

## A reusable sufficient condition

[`Rectangle.of_cover`](Corner/Quadrant.lean) starts with any full rectangle on a blank walk, strictly eastward drift and nonnegative northward drift. Suppose that at this time everything in the closed northeast quadrant from the southwest corner, outside the rectangle, has phase zero.

For **any later start and any positive multiple of the period**, any rectangle lying in that quadrant and containing the departures of the proposed block is a certificate for the multiplied drift. There are two steps.

* `quadrant_matches` obtains translation agreement everywhere in the quadrant. For the initial period use the old rectangle and the unwritten blank exterior. All later heads stay in the quadrant, so one-step matching propagates the identity. Compose it for multiple periods.
* `of_quadrant` recovers the leading and forward blank conditions for the proposed rectangle. Once a forward ray leaves the panel it stays outside. During the block no such exterior cell is written. Translation equality then identifies its phase with phases arbitrarily far east. A finite blank-start history has a finite eastern bound, so the phase must be zero.

The hypothesis is sufficient. In this example the computed hull lies in the quadrant. Every competitor must contain the departure cells, even if it extends outside that quadrant.

## A smallest rectangle for any interval

Measure the offsets *a* ≤ *b* from 291. Use **one fixed box** for every integer start in [291 + *a*, 291 + *b*]. Let *n* count the extra 180-step blocks, so the chosen lag is 180(*n* + 1). Write F(*s*) = ⌊*s*/180⌋. The inclusive edges are

| Edge | Coordinate |
| --- | --- |
| West | 2 + F(*a*) + F(*a* + 98) |
| South | −1 + F(*a* + 151) + F(*a* + 57) |
| East | 6 + 2*n* + F(*b* + 125) + F(*b* + 31) |
| North | 6 + 2*n* + F(*b* + 120) + F(*b* + 26) |

[`edge_profile`](Thirteen/Geometry.lean) checks a single 180-departure replay. The last visits to columns 2 and 3 occur at offsets 81 and 179. For rows −1 and 0 the last visits occur at 28 and 122. Columns 5 and 6 first occur at 54 and 148, rows 5 and 6 at 59 and 153. Translating these eight witnesses gives the four bounds. Departures include the first cell and exclude the final landing.

[`exact_interval`](Thirteen/Geometry.lean) proves sufficiency at every intervening start and minimality by inclusion, dimensions and area. It suffices to test a competitor at the endpoints. Their lags may differ provided the lag at the later endpoint is at least the prescribed lag. At the earlier endpoint any positive admissible lag suffices. [`smallest`](Thirteen.lean) removes even that choice by taking *n* = 0 and using the period classification.

| Starts covered | Smallest box, inclusive | Area |
| --- | --- | ---: |
| 291 alone, or all of 291–345 | [2, 6] × [−1, 6] | 40 |
| 320–345 | [2, 6] × [0, 6] | 35 |
| 346 alone | [2, 7] × [0, 6] | 42 |
| 291–471 | [2, 8] × [−1, 8] | 70 |

The original 40-cell box works **exactly** at starts 291 through 345. Combining `rectangle_lags`, `smallest` and the bounds in `area_floor` gives width at least five and height at least seven for every possible certificate. Waiting 29 moves attains both minima. A longer lag cannot improve them.

[**`optimal_area`**](Thirteen.lean) proves that a 35-cell certificate exists exactly when the start offset modulo 180 lies in **29–54 or 123–148**. Thus the first two windows are 320–345 and 414–439, inclusive.

## Reproduce

From `studies/atlas-cohort`, run `python3 -B verify_thirteen_all.py --fresh`. Alongside the Lean proof, the verifier directly simulates the walk, checks 3,605 combinations of start and lag and 950 interval cases, and compares six literal boxes with the Lean definitions.

```lean
import Thirteen
open AtlasFrontier.Verified.LLLLLLRRRRLRL
#check four_onsets
#check rectangle_lags
#check AtlasFrontier.Rectangle.of_cover
#check exact_interval
#check smallest
#check tight_iff
#check area_floor
#check optimal_area
example : hull 29 54 0 = ⟨2,0,5,7⟩ := by rfl
```
