# Counting visits on a translating path

Atlas study paths refer to `studies/atlas-cohort` in the separate `turmite-atlas-proofs` project.

[Lean source](../TurmiteInterop/VisitCount.lean) · [Classification API](Classification.md) · Atlas application

An observed departure can be one of several visits to the same site. Some visits may lie **outside** the period block used for a certificate. The library recovers the exact number of visits on the whole walk by counting phases in one block.

## Use the theorem

Suppose `h : Plan w s` certifies translation from time N with least positive lag p and nonzero displacement v. `h.keys` lists one key per departure at times N through N+p−1, in reverse order to match TurmiteLean history. Keep all duplicates. Two keys agree exactly when the positions differ by an integer multiple of v. For example, under drift (−2,−2) the sites (0,0) and (1,1) are in different groups.

* `h.visit_count c ht` gives the count at the site visited at time t, where `c : h.Clear K` and `ht : K ≤ t`. It equates the key multiplicity to the number of visits through time `t + horizon h.p h.v`. The return bound excludes any later visit. The count includes all earlier departures starting at time zero.
* `h.minimum_of_check c ok` proves `h.MinimumVisits K m` from `ok : checkMinimum h.keys m = true`. This supplies both rank witnesses needed for the rotation test. The earlier block at N may still meet the transient. Only the conclusion requires a cleared block.
* `checkAt_sound` allows a faster proof if a particular least-visited group is known. The checker validates its multiplicity and the lower bound on the other groups. When m is one, membership already gives the lower bound. A proposed witness can come from outside Lean.
* `h.clear_bound` supplies a sufficient cut without a search. For a concrete proof, rewrite `h.keys` using a certified finite computation before reducing the test. The Atlas adapter (`Cohort/Adapter.lean`) does this with `historyBlock` and `Family.counts`.

The counting argument allows arbitrary valid initial tapes. The next example uses the blank initial tape to turn the result into a classification.

```lean
import TurmiteInterop.VisitCount

open TurmiteInterop TurmiteInterop.Itinerary

example {w : Word} (h : Plan w blank) {K m : Nat} {z : Cell}
    (c : h.Clear K)
    (test : checkAt h.keys m (driftKey h.v z) = true) :
    h.Flexible K ↔ rotationTest w m = true :=
  h.rotation_iff (fun _ _ _ => rfl) (h.minimum_of_check c (checkAt_sound test))
```

## Why every phase contributes once

The copy index divides one coordinate by the corresponding nonzero drift component. Subtracting that many copies of the full drift yields `driftKey`. Moving forward q blocks increases the index by q and preserves the key. The pair of index and key recovers the original site.

Fix a late site z. Map each visit to z to its phase modulo p relative to N. The clear condition excludes the early prefix. Two visits in the same phase have the same copy index and therefore the same time. Conversely, take any phase with the correct key. If its position in the block at N is behind z or equal to it, the difference of indices supplies a visit. If it were ahead of z, a future copy of z would land on that original block position. This contradicts clearance. Thus the visit list and matching phases correspond bijectively.

The proof uses this correspondence at **any** cleared cut, even when the cut is not aligned to a block boundary. It builds on [Jillhewar’s chronological grouping and McNamara’s multicolour argument](../NOTICE.md#fixed-path-classification-and-survey).
