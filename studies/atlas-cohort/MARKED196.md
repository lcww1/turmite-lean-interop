# Two gaps share one last mark

[Short note](RESULTS-75497472.md) · [All starts and lags](Marked196/Solver.lean) · [Corner theorem](Marked196/Corners.lean) · [Two edge laws](GapTypes/Slide.lean) · [Audit](verify_marked196.py)

Start the primitive word `LLLLLRLLLRLRLLR` at the origin heading north on an all-zero board. The first translating position is at move **86,450**. The pose and complete readings repeat from **86,451** with least lag 196 and drift (2, 2). The [blank proof](Short30/LLLLLRLLLRLRLLR.lean) also establishes flexibility, with minimum visit count four and an alternative phase of one. The first start admitting a rectangle at any positive lag is **86,484**.

A reading records the departure cell, heading and phase before the update. A rectangle passes when it contains the departures for the proposed lag, the pose translates and the two fields agree on the rectangle and all its forward translates. This is the full rectangle test in [McNamara’s translated-cycler method](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). Agreement on just the cells read by the ant is a different test.

## Which starts pass?

For a positive number *m* of periods the lag is 196*m* and the displacement is (2*m*, 2*m*). [Theorem `all`](Marked196/Solver.lean) rules out other lags and displacements. The [interval proofs](Marked196/Intervals.lean) give the entire schedule. Times below are absolute and inclusive.

| Periods | First pass | Later failures | First permanent pass |
| ---: | ---: | ---: | ---: |
| 1–2 | 86,484 | none | 86,484 |
| 3 | 86,484 | 86,862–86,873 | 86,874 |
| 4 | 86,484 | 86,540–86,873 | 86,874 |
| 5–6 | 86,874 | none | 86,874 |
| 7 and above | 86,876 | none | 86,876 |

Thus 86,876 is also the first time all positive multiples pass together. Seven is the sharp threshold for the last row. The [export](marked196-bands.csv) uses offsets from 86,451 and excludes the upper endpoint of each failed interval.

## Two ways to explain the same failures

Let the offset be *i* = 196*k* + *r*, with 0 ≤ *r* < 196. The [nine one-period hulls](marked196-geometry.csv) give the southeast corner of the tight *m*-period box.

```text
east  = h(r) + 2(k + m − 1)      h = −16 for r < 19, −15 for 19…88, −14 thereafter
south = b(r) + 2k                b =  26 for r < 31,  27 for 31…32,  28 thereafter
```

Every enclosing rectangle contains that corner. All future reads have *x* − *y* ≤ −43. A nonzero cell on the far side of this line stays unchanged. If a passing rectangle swept over it, its phase would have to persist arbitrarily far into the blank background.

**The actual corner.** After the first pass for the chosen multiplier, [`marked_iff`](Marked196/Corners.lean) proves that failure is equivalent to nonzero ink at the unread southeast corner. [`corner_iff`](Marked196/Corners.lean) gives the physical cell and phase in every case. Each row of the [contact export](marked196-contacts.csv) is checked over its entire interval.

| Periods | Failed starts, inclusive | Corner | Phase | Starts |
| ---: | --- | --- | ---: | ---: |
| 4 | 86,540–86,665 | (−8, 28) | 5 | 126 |
| 4 | 86,666–86,677 | (−7, 28) | 13 | 12 |
| 4 | 86,678–86,679 | (−7, 29) | 8 | 2 |
| 4 | 86,680–86,735 | (−7, 30) | 4 | 56 |
| 4 | 86,736–86,861 | (−6, 30) | 4 | 126 |
| 4 | 86,862–86,873 | (−5, 30) | 4 | 12 |
| 3 | 86,862–86,873 | (−7, 30) | 4 | 12 |

**The reduced list.** To decide whether *some* mark blocks a rectangle, one can discard a point if another unread mark lies weakly to its left and above it. The [exterior proof](Marked196/Solver.lean) checks the replay against just (−8, 29), (−7, 30) and (0, 31). The [45-cell overlay](marked196-cells.csv) is numerical. The first actual corner (−8, 28) is safely omitted because (−8, 29) dominates it. A reduced list need not contain the physical corner.

[Theorem `obstruction_iff`](Marked196/Reasons.lean) identifies when each listed point is reached after the first pass. For four periods (−8, 29) blocks offsets [89, 229) and (−7, 30) blocks [215, 423). The overlap of 14 starts gives **140 + 208 − 14 = 334**. For three periods only (−7, 30) intervenes, at [411, 423). The third point contributes no interruption.

This explains the common recovery. During the last twelve starts, (−7, 30) is the sole remaining obstruction on the list for both lags. It is the corner at three periods and lies two columns inside the east edge at four periods. At offset 423 both south edges rise to row 31. The point leaves both rectangles at once.

## Which claims generalise?

The [period-98 example](RETURN60.md) allowed one to invert each of nine extremal marks to obtain one gap. Here the same cell can occur at the corner in different gaps, and one gap visits six corners. Two further limits matter.

* **During the wait.** At 86,484 one period passes and thirteen periods fail. [Theorem `early`](Marked196.lean) verifies a blank corner at (9, 28) for the thirteen-period test. The first pass in the hypothesis must refer to the lag under test.
* **After a pass on another path.** Blank `LLRL` passes at 257,039 for lag 768 and drift (8, 8), then fails for 362 consecutive starts. The corner at the loss is (−26, 57). [Theorem `blank_corner_gap`](Marked196/Contrast.lean) proves that this point and **every forward translate** are blank. Phase 2 at (−26, 59) blocks the newly exposed east edge. At 257,402 the south edge rises past the last obstruction at (−25, 60) in the reduced list.

**The edge version survives.** Under the diagonal solver’s `Tail` and `Boundary` hypotheses, after the entrance wait, consider consecutive starts at the same positive multiple. Orient the axes so the drift is positive and unread obstructions lie beyond the high-X, low-Y side. The [slide theorems](GapTypes/Slide.lean) give two equivalences.

1. Given success at the first start, the second fails exactly when the high-X edge advances and a listed mark lies on that new edge in some forward copy, including copy zero.
2. Given success at the second start, the first fails exactly when the low-Y edge advances and a listed mark lies on that outgoing edge in some copy.

The arriving departure is the discarded one shifted by the lag displacement, so neither extreme decreases. Each edge moves by at most one physical lattice unit in one step. A mark that changes the verdict must lie on the crossed line. The proof uses the physical lattice even for [unequal drift](RETURN92.md). It assumes the solver’s separation and coverage conditions.

## Reuse

Run from the Atlas study directory. The first command also imports the earlier blank LLRL certificate.

```sh
python3 -B verify_marked196.py --fresh --numerical
python3 -B marked196_view.py --output /tmp/marked196.html
```

```lean
import Marked196
open AtlasFrontier.LastFailure
#check Diagonal.Contact.sound
#check Diagonal.Tail.loss_iff
#check Diagonal.Tail.recovery_iff
#check LLRL.blank_corner_gap
open AtlasFrontier.Short30.LLLLLRLLLRLRLLR
#check marked_iff
#check obstruction_iff
#check last_mark
```

Use [`Contact.sound`](GapTypes/Marked.lean) to check a proposed cell and phase over a half-open range. It handles changes of profile and period. An exhaustive converse needs a separate coverage proof. The specialisation here uses [`coverage`](Marked196/Corners.lean) and uniqueness of the corner.
