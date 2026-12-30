# Checking the least translating lag

Atlas study paths refer to `studies/atlas-cohort` in the separate `turmite-atlas-proofs` project.

[Lean source](../TurmiteInterop/LeastTranslation.lean) · [Visit counts](VisitCount.md) · Frontier application (`FRONTIER.md`)

Suppose a trajectory translates by a nonzero vector v every p steps from time N. The certificate may describe several copies of a shorter period. The following test needs only the p positions at departure times N through N+p−1, in **chronological order**. Keep repeated visits.

```lean
import TurmiteInterop.LeastTranslation

open TurmiteInterop TurmiteInterop.Itinerary

example {w : Word} {s : State} {p N : Nat} {v : Cell}
    (ok : Valid w s) (hp : 0 < p) (hv : v ≠ (0,0))
    (tr : Translates w s N p v)
    (test : checkLeast ((List.range p).map fun i => pos w s (N+i)) v p = true) :
    LeastLag (PosPeriod w s) p :=
  checkLeast_sound ok hp hv tr test

-- Two identical two-step translations. A four-step claim fails the test.
example : checkLeast [(0,0),(0,1),(1,1),(1,2)] (2,2) 4 = false := by decide +kernel
```

## Why the finite test works

The existing [period theorem](../TurmiteInterop/PathSpectrum.lean) shows that the least lag q with drift u satisfies p = qd and v = du for some positive integer d. Hence d is at most the absolute value of any nonzero component of v. The checker takes the first nonzero component, so it works for vertical and negative drifts too.

An eventual translation by u already applies from N. To see this, advance a sufficiently large multiple of p, apply the q-step translation there and cancel the common shift. This is `pullback_translation`. It handles a shorter translation whose supplied onset is much later than N.

For each candidate d greater than one dividing p, set q = p/d. Find a pair of positions q steps apart inside the block whose displacement, multiplied by d, differs from v. One such pair excludes d. The theorem requires a verified translating tail. A finite list alone gives no conclusion about future motion.

For `LLLRLLRRRLRR`, p = 196 and v = (−2,2). The only possible d greater than one is two. Departures 0 and 98 of the certified block are (−266,359) and (−269,360). Their displacement is (−3,1), excluding the required (−1,1). For `LLRRLLRLLLLR`, the drift (−1,−1) excludes every d greater than one immediately.

## Using the same block for visit counts

`Plan.keys` uses the **reverse** order inherited from TurmiteLean history. Reverse the chronological block and map `driftKey v` over it to obtain the same list. [GroupedVisits](../TurmiteInterop/GroupedVisits.lean) provides a faster minimum check for longer blocks.

```lean
import TurmiteInterop.GroupedVisits

open TurmiteInterop TurmiteInterop.Itinerary

example {xs : List Cell} {m : Nat} {key : Cell} (h : Grouped.check xs m key = true) :
    checkMinimum xs m = true := Grouped.sound h

example : Grouped.check [(0,1),(0,0),(0,1),(0,0)] 2 (0,0) = true := by decide +kernel
example : Grouped.check [(0,1),(0,0),(0,0)] 2 (0,0) = false := by decide +kernel
```

The proposed key must occur exactly m times. For m greater than one, the checker sorts the list and checks that every run has length at least m. The proof only needs the sort to preserve the multiset. Even if equal keys were split among runs, each passing run alone would establish the lower bound. A singleton witness makes sorting unnecessary.
