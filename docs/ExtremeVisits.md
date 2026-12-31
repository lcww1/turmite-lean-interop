# When a phase counts every departure

[The bound](../TurmiteInterop/ExtremeVisits.lean) · [Sharpness](../TurmiteInterop/FirstSquare.lean) · [Lifetime](../TurmiteInterop/CornerLifetime.lean) · [List checker](../TurmiteInterop/CornerCertificate.lean) · [Walk through 2²⁴](../studies/atlas-cohort/SWITCH16.md)

Consider a square ant starting on blank, facing north, with a cyclic word using both turns. Let *k* be the number of identical turns before the first change. At time *T*, include every position from 0 through *T* in the reached set. Count departures **strictly before** *T*. A southeast extreme is a reached site for which no **other** reached site lies at least as far east and at least as far south. A tie on one coordinate still matters.

**At every extreme, the stored phase is the exact departure count and is at most *k*.** This holds for each of the four orientations, even at the starting cell and even if the head is on the extreme. There is no assumption of eventual periodicity. For example, at the first visit to a new extreme the head is there but the departure count is zero.

## A reusable Lean statement

Using Lean 4.37.1, import the library or just the indicated modules. The Booleans select east over west and north over south respectively.

```lean
import TurmiteInterop.CornerCertificate
import TurmiteInterop.CornerLifetime
import TurmiteInterop.FirstSquare

open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner

example {w : Word} {k T : Nat} {z : Cell} (c : FirstChange w k)
    (e : Extreme true false (Visible (walk w blank T)) z) :
    rank (pos w blank) z T = ink w blank T z ∧ rank (pos w blank) z T ≤ k :=
  c.exact e

example {w : Word} {k : Nat} (c : FirstChange w k) (sx sy : Bool) :
    ∃ z, Extreme sx sy (Reached w (4*k)) z ∧ rank (pos w blank) z (4*k) = k :=
  c.sharp sx sy
```

Here `Visible` means nonzero sites together with the origin and the current position. The [earlier snapshot theorem](Corner.md) shows that its extrema agree with those of the full path. Use `FirstChange.local_count` if all you know is that one horizontal neighbour and one vertical neighbour have never been reached. Those missing neighbours must be adjacent directions, such as east and south.

## Why erasure is impossible there

Each step changes the checkerboard colour. Each turn changes the heading axis. At a fixed site the incoming axis is therefore fixed. If two outward neighbours are missing, the incoming edge must come from the available neighbour on that axis and the outgoing edge must use the available neighbour on the other axis. This forces the same turn on every completed visit. At time zero the virtual predecessor is (0, −1), which either first turn reaches at time three. Before that, each site has at most one departure.

A departure of rank *k* would require the opposite turn to the departure of rank zero. Hence at most *k* departures occurred. This count is smaller than the word length, so reduction modulo that length lost nothing. The first *k* circuits of the initial unit square attain equality at all four extremes simultaneously, at move 4*k*.

* `new_head` proves that after at least three moves a reached extreme whose forced turn disagrees with the first letter must be the current head, with no earlier visit.
* `FirstChange.lost` proves that after another departure from a site already at the bound, the two neighbours cannot both remain missing. A distant competitor may destroy extremality sooner.
* `Extreme.between` rules out a return to extremality in the same direction once lost. It needs no assumption about the word.
* `FirstChange.column` applies along an interval of zero phases excluding the head. When the next column is known to be untouched over the interval, either every site in the original interval has been reached or none has. A reached zero must have a positive number of departures. It cannot have another untouched neighbour above or below, so reachability propagates in both directions.

The [26-move example](TurnPrefix.md) shows that even a site already at the bound can lose its place without another visit. The same example works for every word with the specified first seven cyclic turns.

## Certifying a whole boundary

Supply a list of pairs (cell, count), two orientations, a storage frame and a sparse snapshot. `Marks.verify` checks visibility and phases, pairwise non-domination, and coverage of the origin, head and nonzero cells. It can skip the interior of a tile when its outermost corner is already covered. `Marks.history` uses a proved walk endpoint and `FirstChange` to turn this check into an equivalence for **every** cell and count. To use the list length, also check distinctness, as in [the example](../studies/atlas-cohort/Switch16/Checkpoint.lean).

The [tests](../Tests/Extreme.lean) cover a zero at the current landing, a missed extreme and an incorrect phase. Outside these hypotheses, zero alone still permits full cycles. Even a single-turn word can erase the initial square. The proof uses the chronological visit ranks of Atharva Jillhewar and Tim McNamara’s multicolour treatment, with [references and scope](../NOTICE.md).

[Next, test for the first step that displaces a site](CornerLoss.md).
