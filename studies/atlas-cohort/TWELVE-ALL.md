# Could a different lag start the highway earlier?

[Four onsets for LLLLLRRLLRLL](TWELVE.md) · [Main theorem](TwelveAll.lean#L110) · [Interactive comparison](FRONTIER2060.md#tracker) · [Proof audit](REVIEW2060.md)

**No.** Start the primitive ant `LLLLLRRLLRLL` from blank at the origin facing north. For each positive integer lag *q* and integer vector *v*, compare time *t* with time *t + q*, translating the earlier position by *v*. Allow a different choice of lag and drift for each question. The first four rows ask for a single choice that works at **every** *t* ≥ *T*. A turn comparison needs only the lag.

| What must agree? | Such a witness exists exactly when |
| --- | ---: |
| Position | *T* ≥ **162** |
| Position and heading | *T* ≥ **163** |
| Relative turn alone | *T* ≥ **163** |
| Position, heading and the pre-write phase under the head | *T* ≥ **187** |
| A full rectangle at *T* meeting [McNamara’s conditions](TWELVE.md) | *T* ≥ **223** |

The same lag **74** and drift **(1, 1)** supply every positive case, with a suitable panel in the last row. The question is existential at each start. There is no requirement to construct a rectangle for every multiple of 74. The rectangle test uses axis-parallel boxes, full overlap equality, a blank leading edge and a blank strip ahead. A masked certificate can succeed earlier. The heading and phase are compared literally, with no rotations, reflections or symbol relabelling. Observations see the current cell. They do not compare the entire infinite tape.

## Why a longer period cannot help

The [fixed-lag proof](Twelve/Onsets.lean#L157) supplies the witnesses and exact thresholds for lag 74. The remaining issue is the lower bound when the lag is free.

**A reusable argument for sequences.** Suppose *f(t + p) = A(f(t))* first holds permanently at *B*. If another relation *f(t + q) = C(f(t))* started earlier, it would apply at both *B − 1* and *B − 1 + p*. Since *q* is positive, the first relation already works at *B − 1 + q*. Commuting *A* and *C* and cancelling the injective map *C* would give the first relation at *B − 1*, a contradiction. [`AtlasFrontier.onset_bound`](Corner/Onset.lean#L14) works on any type with these two properties. It also covers *B = 0*.

Apply this to positions, poses and observations. For turns the two maps are the identity. [`turns_iff`](TwelveAll.lean#L26) recovers the turn from two consecutive headings and checks opposite turns at 162 and 236. The first repeated pose therefore coincides with the first permanently repeated turn sequence. The three exceptional read pairs after 162 all prescribe L. [`valid_read`](TwelveAll.lean#L137) proves that every phase is below 12, so the default branch of the turn lookup is unreachable.

**Possible velocities.** Starting sufficiently late, advance 74*q* moves in two ways. Repeating lag *q* 74 times gives displacement 74*v*. Repeating lag 74 *q* times gives (*q*, *q*). Equality in the integer lattice forces

> *q* = 74*m* and *v* = (*m*, *m*) for an integer *m* ≥ 1.

[`multiples`](TwelveAll.lean#L45) proves this for every eventual positional translation. It applies to any candidate rectangle through the readings it implies. A [separate proof](TwelveAll.lean#L179) now gives all positive turn periods from any start *T*. The conditions are *T* ≥ 163 and divisibility of the lag by 74. The [turn and pose theorem](CORNER.md#a-related-theorem-for-turn-sequences) explains why.

## Why the corner still obstructs every longer rectangle

[`any_rectangle`](TwelveAll.lean#L95) first gets *T* ≥ 187 from the observations. Suppose *T* ≤ 222. Since *q* ≥ 74, the departures at 222 and 254 belong to the proposed period. Every axis-parallel box containing their positions (1, 3) and (3, −1) contains *z* = (1, −1).

1. At 187 the phase at *z* is zero. At 261 the phase at *z* + (1, 1) is three. Once observations agree, the paired heads cannot visit discrepant sites, since they would read different phases there. The [conflict persists](Twelve/Persistence.lean#L33) at *T* and *T* + 74.
2. The [verified rectangle at 223](Twelve/Walk.lean) contains (2, 0). Time *T* + 74 lies between 261 and 296, inside its first period. Propagate the phase at (2, 0) by another *q* − 1 periods. This gives the same phase at *z* + (*q*, *q*) at time *T* + 74*q*.
3. Over 74 of its own periods the proposed rectangle must carry the phase at *z* to that very site and time. This contradicts step 1. The argument uses the full propagation theorem even when the translated site lies outside the starting box.

This [common multiple argument](CORNER.md) includes *q* = 74. The parameter `track` is the blank orbit of `band.word`. The starting panel at 187 omits the corner by its mask. `At223.band` and `Margin.band` use the same word on two different full panels.

## A second distinction in the size of the certificate

The smallest rectangle at 223 is [4 × 7](Twelve.lean), with 28 cells. Now require **one fixed box** to certify every start 223 through 296 at lag 74 and drift (1, 1). [`fixed_box`](TwelveAll.lean#L155) gives a sharp minimum of **5 × 8**, or 40 cells.

The start at 223 forces the southwest corner (2, −1). The departure at 290 is (5, 5), so its translate at 364 is (6, 6). That departure is the last one in the period starting at 291. A common panel must therefore include [2, 6] × [−1, 6]. The [delay lemma](Twelve/Delay.lean) proves that this box suffices. A copy translated once per period supplies all subsequent starts. This minimum is for a box kept at the same coordinates throughout the first cycle of starts. Individual times can have smaller certificates.

## Reuse

From `studies/atlas-cohort` run `python3 -B verify_twelve.py` for the fixed-lag comparison and `python3 -B verify_twelve_all.py --fresh` for the unrestricted theorem, the shared box and the kernel replay of their dependencies.

```lean
import TwelveAll

open AtlasFrontier.Verified.LLLLLRRLLRLL

#check AtlasFrontier.onset_bound
#check four_onsets_any_lag
#check fixed_box
```

The [Atlas and McNamara attribution](TWELVE.md) applies throughout. The original highway, three recorded starts, rectangle criterion and sampled certificate predate these proofs. The results here concern exact lower bounds and explicit witnesses for this blank trajectory. No priority claim is made.
