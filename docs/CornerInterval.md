# Checking a frontier over an interval

[Source](../TurmiteInterop/CornerInterval.lean) · [Three-move test](../Tests/CornerInterval.lean) · [Long example](../studies/atlas-cohort/SWITCH48.md)

A list of positions can certify the entire outer boundary in one corner order over many moves. Check **presence at the start** and **coverage at the end**. Do this separately for each order. The lists need no visit counts.

## The argument

In the northeast order, a point covers another if both its coordinates are at least as large. Reverse either comparison to change corners. Coverage includes equality. A *frontier* is the set of maximal points in that order.

Let $P$ be a set of positions reached through some time, including the head. A list $M$ represents its frontier if

1. every listed point belongs to $P$,
2. two comparable listed points must be equal, and
3. every point of $P$ is covered by a listed point.

The [structure](../TurmiteInterop/CornerInterval.lean) is called `Boundary`. Reordering or repeating entries does not affect the statement. Use a separate proof of distinctness before interpreting the length as a count.

As the reached set grows, the first condition persists forwards. The third persists backwards. The second involves only the list. In particular, if a list represents two nested sets' frontiers, it represents the frontier of any intermediate set. No ant dynamics are needed for this implication.

```lean
import TurmiteInterop.CornerInterval

open TurmiteInterop Itinerary.Corner

example {sx sy : Bool} {p q r : Cell → Prop} {xs : List Cell}
    (a : Boundary sx sy p xs) (b : Boundary sx sy r xs)
    (lo : ∀ x, p x → q x) (hi : ∀ x, q x → r x) (z : Cell) :
    Extreme sx sy q z ↔ z ∈ xs :=
  (a.between b lo hi).exact_iff
```

## Starting from two replayed snapshots

`Boundary.interval` applies to the blank walk when both turn directions occur in its word. The first snapshot must make every listed point visible. This means the origin, the head, or a site with nonzero phase. `Boundary.lower` tests that condition together with pairwise incomparability. At the last snapshot `Boundary.upper` tests coverage of the origin, head and all nonzero cells. The earlier [visible frontier theorem](../TurmiteInterop/CornerCertificate.lean) and closure of the relevant quadrant give coverage of every reached position, including sites whose colour has cycled back to zero. This step requires the mixed word hypothesis. A failed visibility test alone says nothing about whether a site was visited.

The calls in [the long example](../studies/atlas-cohort/Sweep48/Interval.lean) use different endpoint times for different orders. Counts can change between the endpoints. If a new point arrives at $u$, check the previous interval through $u-1$. Allowing the new point into the earlier cover could hide an earlier change.

## A few moves or a whole lifetime

* `Boundary.add` updates the list under an arbitrary point insertion. A covered point makes no difference. Otherwise the point enters and replaces exactly those entries it covers. The replaced set can be empty.
* `Boundary.step` uses the next head as the new point. The [test](../Tests/CornerInterval.lean) follows the southeast boundary of `LLRLR` through a covered move, an addition and a double loss. The [longer application](../studies/atlas-cohort/Sweep48/Trail.lean) checks 48 successive changes of state.
* `Extreme.lifetime_iff` uses two transitions. A site absent at $a-1$, present at $a$ and $b-1$, and absent at $b$ is extreme exactly for $a \le t < b$. Here presence means membership of this corner frontier. The argument uses the impossibility of returning to the same frontier after a loss. No information about the walk after $b$ is required.

```lean
import TurmiteInterop.CornerInterval

open TurmiteInterop Itinerary.Corner

example : Boundary.insert true true [(0,1),(1,0)] (1,1) = [(1,1)] := by decide
example : Boundary.insert true true [(0,1)] (1,0) = [(1,0),(0,1)] := by decide
```

## Reproduction

From the package root, run the following commands.

```sh
lake build Tests.CornerInterval
lake env leanchecker --fresh --verbose Tests.CornerInterval
```

The small example is independent of the Atlas and all long replay modules.
