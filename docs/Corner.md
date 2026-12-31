# When a blank-looking region has never been visited

[Next, recover exact departure counts and check complete frontiers](ExtremeVisits.md).

[Lean proof](../TurmiteInterop/Corner.lean) · [Counterexample and tests](../Tests/Corner.lean) · [Departure guards](GuardedReplay.md)

A final digit of zero alone cannot count visits. The ant could have written a whole cycle of phases. But a whole region of zeros **can** certify absence of visits under the following hypotheses.

* Start on blank at the origin facing north in the square-ant model.
* The turn word contains both L and R.
* Both the initial and final positions are outside the region.
* Pick east or west, and north or south. From any point in the region, moving arbitrarily far in either chosen direction keeps you inside. A quadrant, a half-plane parallel to an axis, or a union of quadrants facing the same way qualifies.

Then the region has a nonzero digit at time *T* if and only if a departure occurred somewhere in it at a time *t < T*. This is an existential equivalence about the whole region. Individual visited cells inside it may still be zero.

## How to use it

`Closed sx sy R` uses `true` for east or north, `false` for west or south. The proof of mixed turns only needs one index whose turn differs from the first. The theorem handles unbounded regions. If your tape is represented by a packed frame, prove that it decodes to the actual endpoint and include the cells outside the frame in your argument.

```lean
import TurmiteInterop.Corner

open TurmiteInterop TurmiteInterop.Itinerary

def quadrant (z : Cell) := 543 ≤ z.1 ∧ z.2 ≤ 302

theorem down : Corner.Closed true false quadrant := by
  intro z hz a hx hy
  simp [Corner.orient] at hx hy
  unfold quadrant at *
  omega

example (w : Word) (T : Nat)
    (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (outside : ¬quadrant (pos w blank T))
    (zero : ∀ z, quadrant z → ink w blank T z = 0) :
    ∀ i, i < T → ¬quadrant (pos w blank i) :=
  down.untouched mix (by unfold quadrant; decide) outside zero
```

## Proof idea

Choose a visited site as far as possible in the sum of the two chosen directions. Neither of its neighbours farther into the corner can have been used. The two endpoint assumptions take care of the first arrival and last departure. Every passage through this site must turn between the other two neighbours. The incoming axis is fixed by parity, so the turn at this site must always be the same. A positive number of visits that leaves phase zero includes every turn in the word, a contradiction. In the other direction, a nonzero digit on an initially blank plane requires a visit.

The mixed-turn assumption matters. The [one-phase counterexample](../Tests/Corner.lean) enters a southwest quadrant, makes a full four-step circuit and returns to blank outside it.

Two applications use different directions. The [corner switch](../studies/atlas-cohort/SWITCH-GUARD.md) tests 106 tiles in a southeast quadrant. The [long control](../studies/atlas-cohort/Clear100/Sharp.lean) uses a southwest region to separate the future path from the initial history.

## Recovering extreme sites without endpoint restrictions

For each of the four directions, a reached site is **extreme** if no other reached site is at least as far in both chosen coordinates. The [history theorem](../TurmiteInterop/CornerHistory.lean) recovers the entire Pareto frontier from the nonzero support together with the origin and the current head. For this version, neither endpoint needs to lie outside a specified region. A newly reached site with phase zero counts.

```lean
import TurmiteInterop.CornerHistory

open TurmiteInterop TurmiteInterop.Itinerary

example (w : Word) (T : Nat) (z : Cell)
    (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i) :
    Corner.Extreme true false (Corner.Reached w T) z ↔
      Corner.Extreme true false (Corner.Visible (walk w blank T)) z :=
  Corner.extreme_iff mix T true false z
```

For any closed region, `Closed.history_iff` equates the existence of a reached site in it with the existence of a visible witness, including the endpoints. Apply this to the quadrant beyond any reached site *z*. When *z* is extreme the witness must be *z* itself. Conversely, a second reached site dominating a visible extreme would have a visible witness at least as far out, a contradiction.

The [last shared site](../studies/atlas-cohort/LastFailure/Vanishing.lean) in the long control illustrates the limit. At time 102,375,907 its phase is zero after 16 departures and stays zero forever. A single cell’s history need not be recoverable. Run `python3 -B corner_history.py --check --html /new/path/corners.html` from `studies/atlas-cohort` to compare all four directions on 16 snapshots of two walks. The viewer uses numerical histories. The tracker command in the [verification guide](Verification.md) also writes the linked companion pages.
