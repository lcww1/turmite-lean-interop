# When does the second site disappear?

[Lean theorem](../TurmiteInterop/CornerRay.lean) · [Snapshot version](../TurmiteInterop/VisibleRay.lean) · [Small tests](../Tests/CornerRay.lean) · [31 landings](../studies/atlas-cohort/RESULTS-SWITCH40.md)

At time *t*, the reached set contains every position from the blank start through the current head. Consider its northwest boundary. Suppose C is extreme, A has been reached, and the next landing is D. Fix the following relative coordinates.

```text
                     ↑
                     ·    open ray from A
                     ·
        D (0,1)      A (1,1)
        C (0,0)      B (1,0)
```

The only guaranteed loss is C. **A also loses its place exactly when the open ray is clear.** A point on that ray would have stopped A being extreme before D arrived. The two sites are the only possible losses in this order. B need never have been visited.

To see this, any reached point dominating A strictly must have x ≤ 1 and y ≥ 1. Any with x ≤ 0 would have disqualified C. So all blockers lie on the ray x = 1, y ≥ 2. Conversely every point there blocks A. A site displaced by D must have x ≥ 0 and y ≤ 1. If y ≤ 0, C already dominates it. Otherwise y = 1. The site cannot be D itself since D would already dominate C. Then x ≥ 1 and A already dominates it. The only survivors of these two tests are C and A.

## Applying the theorem

Both choices of axis and all four orders are supported. The booleans select east and north, respectively. Use departure clock *t* and landing clock *t + 1*. The statement does not require a previous loss, a mixed word, or a particular four-step approach.

```lean
import TurmiteInterop.CornerRay
open TurmiteInterop TurmiteInterop.Itinerary.Corner

example (w : Word) (t : Nat) (z : Cell)
    (extreme : Extreme false true (Reached w t) (0,0))
    (seen : Reached w t (1,1))
    (next : pos w blank (t+1) = (0,1)) :
    (Extreme false true (Reached w t) z ∧
      ¬ Extreme false true (Reached w (t+1)) z) ↔
      z = (0,0) ∨ (z = (1,1) ∧ ∀ y,
        OnRay false true (0,0) (0,1) (1,1) y → ¬ Reached w t y) := by
  have g : Flank false true (0,0) (0,1) (1,1) := by decide
  exact g.losses extreme seen next z
```

* If the evidence already gives both extremes, [DoubleLoss](DoubleLoss.md) also covers a second site farther from the landing.
* If the rule uses both turns, import `TurmiteInterop.VisibleRay`. The theorem `Flank.visible` lets you search only the **nonzero support plus the origin and current head**. From a historical blocker, take the outward quadrant at that point. The existing `Closed.history_iff` supplies a visible point there. It must still lie on the ray. This proves existence, without recovering every erased visit.
* Checking just one or two neighbouring cells is insufficient. The [example at 5,886](../studies/atlas-cohort/Sweep40/Gap5886.lean) has a blocker at distance three despite two unvisited intermediate cells.
* The [matching windows](../studies/atlas-cohort/RESULTS-SWITCH40.md#what-a-local-observer-misses) strengthen this obstruction. At two northwest landings on the same walk, the 9 × 9 phases, incoming heading, last four reads and first 54 ray queries agree. Only one landing displaces A.
* For positive *t*, [Extreme.unique_order](../TurmiteInterop/CornerOrders.lean) excludes a simultaneous loss in another order. At the first move that conclusion can fail.

Run `lake build Tests.CornerRay` in the repository root. The tiny geometric test and the LLRLR example use no Atlas data.
