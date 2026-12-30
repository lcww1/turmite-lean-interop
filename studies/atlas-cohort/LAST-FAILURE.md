# The last failed highway rectangle

[Interactive examples](last-failure.html) · [Lean proofs](LastFailure.lean) · [Checks and attribution](REVIEW24504.md) · [Atlas scan](gap-scan.csv) · [Programme](PROGRESS.md)

**A successful rectangle can be followed by several separate intervals of failure.** On the blank walk of the primitive rule `LLRL`, full observations translate after 256,241 moves. The first rectangle works at 256,284. Two gaps follow. Only from **256,854** does every start work. Changing the lag, drift or size of the rectangle cannot fill either gap.

A second theorem makes the number of gaps arbitrarily large **at lag 18 on a finitely seeded board**. One extra mark suffices, even though the head never sees it. Is the number of gaps at the least observation lag unbounded as the primitive rule varies on a blank board? We leave this open.

## The two gaps on blank LLRL

Use a square lattice, north up, east right, an initially north-facing head and phase zero at every site. At time *t*, exactly *t* moves have finished. The next departure reads the old phase, turns according to its letter, advances the phase cyclically and moves. A full observation records position, incoming heading and old phase. The least position and full observation lags for this walk are both 384, with drift (4, 4). Position translation begins at 256,240. The incoming headings disagree there and the full observations translate from the next move. These trajectory facts are in the [prior Atlas record](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/04/LLRL.md), which credits the volunteer project and McNamara. [The Lean clock proof](LastFailure/Classification.lean) establishes the earliest times on this blank walk.

| Inclusive starting times | Rectangle possible? | Number of starts |
| --- | --- | ---: |
| 0–256,283 | No | 256,284 |
| 256,284–256,317 | Yes | 34 |
| **256,318–256,469** | **No** | **152** |
| 256,470–256,701 | Yes | 232 |
| **256,702–256,853** | **No** | **152** |
| 256,854 onward | Yes | Unbounded |

A **gap** is a maximal run of failed starts with successful starts on both sides. The initial wait does not count. The [fixed-lag result](LastFailure/Blank.lean) proves every row at lag 384. The [arbitrary-lag result](LastFailure/Classification.lean) uses the least-lag spectrum and [lag reduction](Corner/Reduction.lean). Every possible later lag is a positive multiple, with the corresponding multiple drift. A successful multiple would force success at 384 at the same start. The converse can fail, as [LLR illustrates](FINAL-R.md).

At the first gap the bottom-right corner of the departure box is (−37, 50). This is a conflict, and so is its translate (−33, 54). At 256,470 the lower edge rises to row 51. Exactly one lag after the first gap begins, (−33, 54) becomes the corner itself. This second cell sets the last failure. It remains at the corner until the edge rises at 256,854. The head continues its regular motion throughout. In the [explorer](last-failure.html), select the first gap and advance 384 moves to compare the two corners.

## How to calculate the last failure

Fix a positive lag *p*, a nonzero integer drift *d* and a blank walk whose full observations translate at every time from *T*. Let *Bₜ* be the phase field after *t* moves. Use [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). The panel must contain all *p* departures. The final arrival can lie outside. The end pose must be the translated start pose, phases must match on the overlap, the leading cells must be blank and so must the part of every forward translate outside the original panel. See the [precise predicate](Eleven/Rectangle.lean).

1. Form the finite conflict set **D** of cells *z* with *Bₜ₊ₚ(z+d) ≠ Bₜ(z)* at *t = T*. Both boards have finite support. [Conflict persistence](Twelve/Persistence.lean) and [agreement](Corner/Reduction.lean) make this same set valid for every *t ≥ T*, including starts strictly between period boundaries.
2. For each residue *0 ≤ r < p*, let *Wᵣ* be the smallest inclusive axis-aligned box of the departures from *T+r* through *T+r+p−1*. A single departure list of length *p*, followed by its translate, supplies every box. At start *T+r+kp* the tight box is *Wᵣ+kd*.
3. The start fails exactly when some *z ∈ D* belongs to *Wᵣ+jd* for an integer *j ≥ k*. Necessity of avoiding such a cell follows from propagation of any larger successful rectangle. Conversely, the union of the translated tight boxes from copy *k* forward is closed under the drift. On this union phases agree. On each ray past the box, equality propagates until it meets zero by finite support, giving the blank exterior and leading edge. This is [`cycle`](LastFailure/Schedule.lean), using [`of_region`](Corner/Region.lean).
4. For each cell and box, find the last possible copy by integer division. For a coordinate interval [*a*, *b*], target *x* and drift component *u*, the upper bound is ⌊(*x−a*)/*u*⌋ if *u* is positive and ⌊(*b−x*)/(−*u*)⌋ if it is negative. A stationary component imposes membership only. Take the smaller available upper bound. Reject a negative candidate. At the candidate, test actual membership on **both** axes. If it misses, every smaller copy misses as well because the remaining moving-edge inequalities are lower bounds. This last test handles jumps over a panel and incompatible coordinate intervals. [Lean proof of the signed calculation](LastFailure/Rays.lean)
5. Let *hᵣ* be zero if no cell hits, otherwise one plus the largest hitting copy. The exact decision is **success iff k ≥ hᵣ**. Thus success persists under adding *p* to a start, while adding one can take it away. A residue with *hᵣ > 0* contributes the last failure *T+r+p(hᵣ−1)*. Take the maximum over these residues. If there are none, the entire tail is good.

This explains why the last failure is a **direct** contact even though an earlier start can fail because of a distant copy. A more distant hit would itself be a later failed start. All results at a specified lag refer to the given tail. Without a proof that *T* is earliest, the computation says nothing about starts before *T*.

For blank `LLRL` the [compressed answer](LastFailure/Data.lean) has four rows.

| Residues from 256,241 | First successful cycle |
| --- | ---: |
| 0–42 | 1 |
| 43–76 | 0 |
| 77–228 | 2 |
| 229–383 | 0 |

The maximum comes from 256,241 + 228 + 384 = **256,853**. A search that stopped at the first good start would miss 304 later failures.

### How many gaps?

Count a gap at its first failure immediately after a success. Ignore any initial wait. For each residue *r*, compare its height to the height at the next start. Use *hᵣ₊₁* within the period and **h₀ − 1** at the wrap, because that next start is already one cycle later. Take the positive part of the difference between the adjusted next height and the current height. **The sum of these rises is the exact gap count.** The calculation needs only a single period of thresholds, however late the last failure is.

To see this, let the successful predecessor be *T + r + pk*. Its cycle *k* is at least the current height. For the next start to fail, *k* must be strictly below the adjusted next height. The integers between those bounds give all the interruptions exactly once. Every such interruption ends because each residue eventually succeeds. The [Lean proof](LastFailure/Gaps.lean) constructs a list of their starting clocks, proves membership in both directions, rules out duplicates and derives the length formula. The formula works for any success predicate with those thresholds.

In the table above the single rise from zero to two at residue 77 accounts for both gaps. The wrap contributes nothing. For the marked example below the only rise is from zero to *n+1*.

### How many box calculations?

Lean proves a [sharp bound on the number of runs of identical boxes](LastFailure/Complexity.lean) among *p* consecutive starts. It is at most **1 + 2(|dₓ| + |dᵧ|)**. Moving the start forward replaces earlier departures by their translates. Each of the four edges moves monotonically in its own drift direction. Across a period each edge moves by at most its coordinate displacement. Whenever the box changes, at least one edge moves by an integer unit. Counting the total edge movement gives the bound.

For drift (4, 4), [Lean checks that all 17 runs occur](LastFailure/Sharp.lean) among the 384 starts of LLRL. They yield just four runs of equal thresholds. The scan computes each box change in one pass using suffix minima and shifted prefix maxima after orienting the axes. With *b* box runs and *c* retained conflicts, it needs at most *bc* contact tests after building the two boards and the departure list. This bound counts contact tests, excluding replay, conflict extraction and reporting intervals. The simple Lean reference implementation recomputes each hull. Its correctness is independent of this optimisation.

## One unread mark gives arbitrarily many gaps

[McNamara’s exact-footprint experiment](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) credits Hao Ke and demonstrates why an unread mark can defeat a rectangular certificate. Here we count all the later interruptions caused by a single mark.

Keep the rule `LLR`, lag 18, drift (−1, −1) and the same time-zero pose. For any positive integer *n*, set the phase at (−1−*n*, −1−*n*) to 1. Leave the rest blank. [Lean proves](LastFailure/Seed.lean) that **every observation from time zero is unchanged**. The first 39 departures have first coordinate at least −1. Thereafter every departure satisfies *y < x*, a strict inequality preserved under translation.

Write *S = 39 + r + 18k*, with *0 ≤ r < 18*. The [seeded theorem](LastFailure/Many.lean) gives the exact answer at this lag.

> A rectangle fails precisely when **13 ≤ r ≤ 16** and **0 ≤ k ≤ n**.

In those four residues the tight departure box touches the diagonal at (−1−*k*, −1−*k*). The extra mark lies in its forward sweep exactly while *k ≤ n*. Enlarging the box cannot help. Outside the panel the mark violates the blank exterior. Inside, its translated partner is blank, so either overlap or the leading condition fails. In every other case the tight blank certificate transfers.

The failed intervals are [52 + 18*k*, 55 + 18*k*] for *k = 0, …, n*. The first interval, 52–55, already occurs on blank LLR. The mark adds *n* more intervals, giving exactly *n+1* gaps on the tail starting at 39, separated by 14 good starts. Every start from *56+18n* works. Changing only the distance of an unread mark therefore rules out any bound depending just on this rule, lag and drift for finite seeds. This seeded statement fixes the lag at 18.

## Reuse in Lean

From `studies/atlas-cohort`, build `lake build LastFailure`. This is a study target, so downstream users need the study and its pinned path dependencies. It adds no import to the main interoperability library.

```lean
import LastFailure
open AtlasFrontier.LastFailure AtlasFrontier.FinalR.LLR

#check solve_correct
#check Correct.query
#check Correct.last
#check Correct.none_iff
#check Correct.permanent
#check LLRL.any_lag
#check Gaps.spec
#check Gaps.unique
#check Gaps.length
#check Seed.gaps
#check Seed.interruptions
#check Seven.arrival_iff
#check Seven.starts
#check Seven.seven

example : Correct band.word 39 18 (-1,-1) (solve band.word 39 18 (-1,-1)) :=
  solve_correct clock.events (by decide) (by decide)

#eval lastFailed 39 18 (solve band.word 39 18 (-1,-1))
#eval lastFailed 256241 384 LLRL.rows
#eval Gaps.starts (threshold LLRL.rows) 256241 384
#eval Gaps.count (threshold LLRL.rows) 384
```

The four evaluations give `some 55`, `some 256853`, `[256318, 256702]` and `2`. In general the list groups starts by the residue of the preceding success. Sort it for chronological order. Queries take an offset from *T* while `lastFailed` returns an absolute clock. [`solve`](LastFailure/Automatic.lean) computes directly from blank. Its proof requires the observation law. A guessed tail does not establish a highway. For longer histories, `checkpoints_correct` uses two segmented checkpoints and a verified path. The [compressed verifier](LastFailure/Profiles.lean) checks a proposed box on a whole interval of starts by enclosing the union of departures and witnessing each face in the common block. It checks every residue and every merged threshold. The [inventory checker](LastFailure/Inventory.lean) can prune conflicts outside a broad sweep and prove the observation law from the exact departure rays.

| Rule | Tail start | Lag | Failed starts on this tail | Permanent from |
| --- | ---: | ---: | --- | ---: |
| `LLR` | 39 | 18 | 52–55 | 56 |
| `LLR` | 39 | 36 | 39–55 | 56 |
| `LLRRRLRLLRLLLRR` | 334 | 326 | 334–354 | 355 |
| `LLRRRLRLLRLLLRRR` | 275 | 386 | None | 275 |
| `LLRL` | 256,241 | 384 | Three runs above | 256,854 |

The [four earlier cases](LastFailure/Examples.lean) serve as regression tests. The last row starts with [segmented replay](LastFailure/Replay.lean) from blank. [`LLRL.classified`](LastFailure/Classification.lean) independently recovers a visit minimum of one and [flexibility](Frontier/Classification.lean) on this path. Some class modulo the full drift has only one departure in a period. On suitable alternative initial tapes the same position sequence permits all positive multiples as least observation lags, and also an observation sequence with no eventual period.

## How common are multiple gaps?

A [numerical scan](gap-scan.csv) used the 3,931 of 4,880 pinned Atlas spellings with *T + 2p ≤ 100,000,000*. Here *T* is the full observation onset in the catalogue and *p* its listed least period. No claim of representative sampling is intended. The scan counts gaps only from that catalogue clock and only at that lag. A later-than-earliest input clock could hide gaps. Each spelling is counted once. Proper powers can share a trajectory.

| Gaps | Primitive | Proper powers | Total |
| ---: | ---: | ---: | ---: |
| 0 | 3,887 | 23 | 3,910 |
| 1 | 11 | 5 | 16 |
| 2 | 2 | 1 | 3 |
| 4 | 1 | 0 | 1 |
| 7 | 1 | 0 | 1 |

The five rows with multiple gaps are `LLRL`, its square `LLRLLLRL`, `LRLLLRLRRLLLLLR`, `LLRLRLRLRLLRLRRL` and `LLLLRLLRRLLL`. The last gives the sample maximum at lag 404. Seven failed runs of length 298 begin at 75,971,392 + 404*j* for *j = 0, …, 6*. The [direct checker](gap_direct.cpp) reproduced every gap-positive row by testing the rectangle clauses at each start through a full successful period. Only the first of these five rows has a proof of the whole gap pattern **from blank** here.

The [recovered thresholds](verify_gaps.py) distinguish two ways to get multiple gaps. On blank LLRL, a single rise of two gives two identical gaps one lag apart. At lag 928 on `LRLLLRLRRLLLLLR`, the numerical schedule has **two different rises of one** at residues 531 and 641. The resulting gaps last 8 and 538 starts. They both begin in cycle one. The longer crosses the boundary into cycle two. In contrast, `LLRLRLRLRLLRLRRL` has one rise of four at residue 272. The four gaps of length 36 begin exactly one lag apart. Establishing the two-rise example in Lean would test a different mechanism from the repeated gaps of LLRL and the following seven-gap example.

## Seven gaps from a local entrance

For `LLLLRLLRRLLL` we can go further than the numerical scan. [Lean proves the complete lag-404 schedule](LastFailure/Seven.lean) **conditional on one entrance**. At 75,970,884 moves the head must be at (−36, 472), facing north. On the forward sweep of the box [−46, −36] × [471, 483] by (−2, 2), the field must agree exactly with [the packed entrance](LastFailure/SevenData.lean). That includes blankness at every unlisted cell of this infinite region. No phase outside it matters. `Seven.arrival_iff` expresses the hypothesis using the ordinary Atlas entrance predicate.

The numerical replay has 387,901 nonzero sites at this time, only 60 in the sweep. The [local replay theorem](LastFailure/Local.lean) checks one period using the proposed field, proving the 404 departures and the resulting field on the sweep under that hypothesis. The two fields have exactly six conflicts there. Lean checks that none lies on a future departure ray. This establishes the full observation law and yields the following thresholds.

| Residue | First successful cycle |
| --- | ---: |
| 0–103 | 1 |
| 104–401 | 8 |
| 402–403 | 0 |

The sole rise has size **8 − 1 = 7**. After an initial wait of 402 starts, two consecutive successes lead into cycle one. In each of cycles one through seven there are 298 failures, then none in cycle eight or later. The last failure is **75,974,113**. The result is conditional at the stated lag. The original entrance and the minimality of this clock and lag are outside this proof. This gap theorem does not change the ledger of visit-count classifications.

[Reproduction, provenance and critical review](REVIEW24504.md) · [Earlier rectangle results](FINAL-R.md)
