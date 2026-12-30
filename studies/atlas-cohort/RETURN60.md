# Nine marked corners for LLLLLLRRLRRR

[Short note](RESULTS-67108864.md) · [All failed intervals](return60-bands.csv) · [Profiles and marks](return60-geometry.csv) · [Four clocks](return60-verified.csv) · [Audit](verify_return60.py)

## Read the theorem

In the Atlas study, import the following module. The example uses no entrance assumption.

```lean
import GapReturn60.Corners
open AtlasFrontier.GapReturn60.LLLLLLRRLRRR

example (S : Nat) :
    Pass 60 S ↔ 560909 ≤ S ∧ (S < 560965 ∨ 561007 ≤ S) ∧
      (S < 561063 ∨ 561105 ≤ S) :=
  (last_return S).2

example (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 561105 ≤ S :=
  common S
```

Here `Pass m S` abbreviates the existence of a rectangle at absolute move *S*, lag 98*m* and displacement (*m*, *m*). The rectangle is free to be larger than the tight departure box. [`all`](GapReturn60/Return.lean) covers arbitrary lag and signed displacement. A successful test requires *S* ≥ 560,150, positive lag divisible by 98 and the indicated displacement. [`verified`](GapReturn60/Solver.lean) supplies the four sharp onsets via the [shared spectrum](Short62/Spectrum.lean). They are 560,147 for position, 560,148 for pose or relative turns, 560,150 for full observations and 560,223 for the first start admitting a rectangle at some positive lag. The least lag already works at 560,223. The first time when **all** positive multiples work is 561,105.

## How the proof closes

1. [Replay from blank](GapWalk/LLLLLLRRLRRR.lean) to 560,146 using sparse snapshots. [Convert the endpoint](GapReturn60/LLLLLLRRLRRR.lean) and check snapshots through 560,248. The four-clock proof uses the failure one move before each relevant start, the exact period and a local inventory. The word is primitive. Its minimum visit count is three and the alternative phase is one.
2. [Turn the finite snapshot into an unbounded statement](GapBlank/Boundary.lean). The physical quadrant is *x* ≥ 58, *y* ≥ −44. In the 192 × 176 replay frame the intersection is just 22 × 128 cells. The frame proof supplies the blank complement. Orient the diagonal coordinates by taking *X* = *y*, *Y* = *x*. This changes neither the word nor the drift. Cells with *X* − *Y* > −99 are beyond all later reads.
3. [Check the boundary](GapReturn60/Solver.lean). Every listed mark is present and unread on the translating tail. Each nonzero unread cell in the quadrant is dominated by a listed one with weakly smaller *y* and weakly greater *x*. There can be other unread cells. The nine representatives suffice because the comparison tests the north and west edges. The proof also checks the active part of the quadrant outside the local sweep.
4. [Compress the unbounded query](GapTypes/Table.lean). In a finite band of multipliers, let *H* and *L* be the high and low oriented edges before adding the extra periods. For stride *u* a mark with *X* − *Y* > *H* + (hi − 1)*u* − *L* is beyond every box and every forward translate in that band. The difference is invariant under the diagonal shift. This extra test certifies 1–23 in one row. The unbounded band uses no finite upper endpoint.
5. [Read off the returns](GapReturn60/Return.lean). The nine table bands cover all positive multipliers. The column `failed_until` is exclusive and offsets are measured from 560,150. A blank last multiplier denotes an infinite band. The exact first success follows from `first` and `start`. The predicate `Gap` requires a pass immediately before and another pass later. Theorems `gaps`, `interrupted_iff` and [`width`](GapReturn60.lean) therefore exclude both the initial wait and spurious subdivisions of an interruption.

## A geometric inverse

For a mark (*x*, *y*) in the proved list, put *k* = *x* − 57 and *m* = *y* − *x* + 97. Its gap starts at 560,181 + 98*k*. [`from_marks`](GapReturn60/Corners.lean) gives both directions. Distinct marks cannot give the same multiplier and start since those determine the corner.

| Mark | Period index *k* | Multiplier *m* | Failed offsets, half open |
| --- | ---: | ---: | --- |
| (58, −15) | 1 | 24 | [129, 171) |
| (59, −12) | 2 | 26 | [227, 269) |
| (60, −11) | 3 | 26 | [325, 367) |
| (61, −10) | 4 | 26 | [423, 465) |
| (62, −9) | 5 | 26 | [521, 563) |
| (63, −8) | 6 | 26 | [619, 661) |
| (64, −1) | 7 | 32 | [717, 759) |
| (65, 28) | 8 | 60 | [815, 857) |
| (66, 29) | 9 | 60 | [913, 955) |

The reusable lemma [`Diagonal.Edges.blocked`](GapReturn60/Corners.lean) needs a translating tail with the stated clearance, two attained extreme edges and a nonzero unread corner. If a rectangle existed, the corner would lie in its forward sweep. Repeated field agreement would propagate its nonzero phase arbitrarily far along the drift, contradicting finite support. The case-specific `northwest` and `obstruction` theorems prove each interval of failure directly. Completeness uses the table proof separately. No assertion is made that every walk has a one-to-one correspondence of this kind.
