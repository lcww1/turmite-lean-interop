# What one site can do after a rectangle passes

**Update.** The [complete blank replay](RESULTS-SWITCH56.md) now supplies the entrance for the period-124 switch. This page records the earlier stage.

[Short note](RESULTS-92274688.md) · [Lean entry point](Opposite.lean) · [Reproduction and attribution](REVIEW92274688.md)

## The site theorem

Fix a word *w* and its north-facing orbit from a blank grid. Write *Fₛ(z)* for the digit at physical site *z* before departure *S*. Fix a lag *q* and displacement *v*. Let *Bₛ* be the tight axis-aligned hull of the *q* departure cells from *S* through *S + q − 1*. Copy *k* is *Bₛ + kv*, starting with copy zero. A **disagreement** in copy *k* means that *z* belongs to that copy and

> Fₛ(z) = ℓ ≠ r = Fₛ₊q(z + v).

Membership is tested separately for each copy. The index does not change the two sites being compared.

Suppose Tim McNamara’s rectangle test passes at *A* for this lag and displacement. In Lean this is `Good w A q v`. It entails a positive lag, nonzero displacement and a translating reading tail. For each fixed physical *z*, [`Clash.classify`](LastFailure/Intervals.lean) gives exactly two possibilities.

* The site has no disagreement anywhere in the sweep at any start from *A* onwards.
* There are integers *0 < lo < stop ≤ q*, an index *j ≥ 0* and two unequal digits. At start *S = A + i + nq*, with *0 ≤ i < q* and *n ≥ 0*, the site disagrees in copy *k* **if and only if** *lo ≤ i < stop* and *n + k = j*. In every occurrence the ordered pair of digits is the same.

One site therefore contributes exactly *(stop − lo)(j + 1)* occurrences. It cannot be counted twice at one start. It can return after a pass only at a strictly smaller copy index. The original rectangle and its copies may still overlap. A gap can be the union of many such intervals.

### Why this holds

1. **Freeze the pair.** Translating readings give equal headings and equal digits at corresponding departures. At a hypothetical first visit to a disagreeing *z*, the later head would read *z + v* exactly *q* steps later. Both digits would still be unequal, contradicting the reading law. The translated update also preserves agreement when the digits match. See [`Clash.frozen` and `Clash.transfer`](LastFailure/Discrepancy.lean).
2. **Move the index.** Advancing by *nq* translates the tight hull by *nv*. Membership of *z* in copy *n + k* now is membership of the very same *z* in copy *k* then. In particular, shift in time by *jq* to test copy *j* in copy zero.
3. **Use the shape of the hull.** Sliding the start by one removes a departure and adds its translate by *v*. Each coordinate extreme moves monotonically in its own drift direction. For a fixed copy, membership of a fixed *z* holds on an interval of starts. [`InCopy.convex`](LastFailure/Intervals.lean) needs only positional translation. The frozen pair makes this true of a disagreement as well.
4. **Use the successful boundaries.** All starts *A + nq* pass, by transfer from *A*. If one site occurred at two different indices in the first cycle, moving both occurrences to copy zero would put them on different sides of such a boundary. Convexity would force disagreement at a pass. Transfer pulls every later occurrence back to the unique first-cycle index and gives the exact count of returns.

The theorem does not require a least period, diagonal motion, finite inventory of marks or finite search cutoff. A claim about a different test region would need a separate membership argument.

### Using the result

In the study package, import `LastFailure.Intervals` for the general result. Import `Opposite` for the case studies as well. This example rules out counting one discrepancy in two overlapping copies.

```lean
import LastFailure.Intervals
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open AtlasFrontier.LastFailure

example {w : Word} {A S q j k l r : Nat} {v z : Cell}
    (ok : Good w A q v) (late : A ≤ S)
    (bad : Clash w S q v j z l r) (also : InCopy w S q v k z) :
    j = k :=
  Clash.single_copy ok late bad also

#check Clash.classify
#check Clash.runs
#check Clash.decreases
#check Clash.cutoff
```

### A mark has two ends

A table of nonzero blockers alone can miss unequal comparisons. On a certified separated side, [`Tail.partners`](GapTypes/Partners.lean) checks either end of a pair and compares the actual digits. If the same lag *q* also passes at start *S + q*, [`Tail.clash_iff`](GapTypes/Single.lean) reduces this to a nonzero blocker facing blank. It also rules out later copies. These are additional hypotheses beyond the site theorem.

On blank `LLRL`, lag 384 passes at 256,284. The [older calculation](GapBlank/Copies.lean) located one stationary phase-2 mark. The [new calculation](Opposite/Incoming.lean) gives all compared sites, including a blank facing that mark.

| Site | Digits | First-cycle offsets from 256,284 | Copies | Occurrences |
| --- | --- | --- | --- | ---: |
| (−37, 50) | 0 → 2 | [34, 186) | 0 | 152 |
| (−33, 54) | 2 → 0 | [34, 186) | 1, then 0 | 304 |

One physical mark explains two gaps, two sites and 456 unequal comparisons.

### Why testing all four corners is insufficient

In the separate gaps below, advancing by one whole test lag takes the path past recovery. The general [tip theorem](GapTypes/Tips.lean) then reduces a search over every corner in every copy to one digit, assuming the certified one-sided geometry. On blank `LLRL`, the southeast corner is the only possible witness. The ant drifts northeast. Any disagreement must lie strictly beyond the path’s diagonal bound. An extremal departure on the east edge excludes the upper corners, and one on the south edge excludes the western corners. Later copies are clear.

Here are the [exact visibility intervals](Opposite/Edges.lean), as half-open offsets from 256,241. The middle column lists every failed test within each interruption. The third column lists just those witnessed by a corner.

| Lag | Gap | Visible at a corner | Missed |
| ---: | --- | --- | ---: |
| 768 | [799, 1161) | [811, 1065) | 108 |
| 3,456 | [1183, 1799) | [1183, 1403), [1415, 1449), [1567, 1613) | 316 |

At 257,039 the 768-move test works. At 257,040 it fails, but every corner in every copy agrees. A corner can certify a failure when it disagrees. Checking only corners cannot certify success. The two gap lengths and the missed counts are arithmetic consequences of the displayed intervals.

## Two blank examples

Offsets below start at the least reading onset *T*. A row gives the first passing offset and all subsequent failures. All intervals are half-open. A blank gap entry means the pass is permanent. Positive lags outside the stated multiples, wrong displacements and starts before *T* cannot pass. For multiplier *m*, the displacement is *m* times the drift.

| Rule | Multiplier | First pass | Later failures |
| --- | ---: | ---: | --- |
| [LLLLLRRRLLL](Opposite/NorthSchedule.lean), T = 143,356, p = 136 | 1–2 | 49 | |
| | 3 | 49 | [161, 185) |
| | 4 | 185 | [297, 321) |
| | ≥ 5 | 321 | |
| [LLRLRRLLLLLLRL](Opposite/SouthSchedule.lean), T = 165,334, p = 260 | 1–14 | 256 | |
| | 15 | 256 | [470, 516) |
| | 16 | 516 | |
| | ≥ 17 | 518 | |

The first common starts are 143,677 and 165,852 respectively. The southwest interruption ends at 165,850. Multipliers at least 17 still need two more moves.

Both drifts are (−2, 2). In signed coordinates *X = y*, *Y = −x*, the northeast corner is the highest *X* and lowest *Y*. For the other transverse corner exchange these coordinates. Suppose a period advances both signed coordinates by *u*. Moving the start by *k* periods and increasing the multiplier by *n* adds *(k + n)u* to the high edge and *ku* to the low edge. The [offset theorem](GapTypes/Offset.lean) also applies to the scaled coordinates used by the diagonal solver.

For `LLLLLRRRLLL`, put *k = n = 1*. The physical change is (−2, 4). The two [distinct stationary marks](Opposite.lean) satisfy that relation. The gaps agree at every offset after translating the start by 136. Measured from each lag’s own first pass they both occupy [112, 136). Each discrepancy is unique and in copy zero. [`no_drift_selector`](Opposite.lean) quantifies over all functions choosing northeast or southwest from the drift alone, on genuine gaps with a disagreement at one of those corners.

## The conditional switch

For `LLLRLLRRLLLLRRR`, use *p = 124*, drift (2, −2). The [entrance](Opposite/SwitchBoundary.lean) specifies the head at (538, 302) facing south and the [panel digits](Opposite/SwitchData.lean) on [537, 543] × [283, 303], endpoints included. Outside the panel, cells with **both** *x ≥ 543* and *y ≤ 302* must be blank. A real mark at (544, 303) lies outside the requirement.

### The final 72 moves into the entrance

A [second Lean proof](Opposite/Approach.lean) gives a sufficient earlier checkpoint. At time *t*, require the ant at (542, 306) facing south and the 154 phases in `Approach.sample` to match the packed state. Also require that **no departure before *t* has both *x ≥ 543* and *y ≤ 302***. Then `Approach.enter` supplies the full entrance at *t + 72*.

The mask contains the original 147 panel sites and 27 additional sites needed by the last 72 moves. Of the 174 sites, 20 are in the guarded region and hence blank. The remaining 154 are checked individually. The proof transports the local replay to a tape that can be arbitrary elsewhere. It preserves the unbounded part of the entrance condition.

Numerically, *t* = 62,357,120. The first two departures in the guarded region are at offsets 9 and 13, both at (543, 302). A guard extending all the way to the entrance would reject this path. The long prefix and its two obligations at *t* are still open.

### From the entrance to the switch

The [one-period replay](Opposite/SwitchLocal.lean) establishes the translating readings using the local forward sweep before the two sides are examined. All departures stay in the strip *834 ≤ x + y ≤ 842*. The corners of the rectangle may leave this strip. In particular the marks at (542, 302) and (542, 286) are outside it and are never read. Each dominates all marks on its own side for the pass test. [`TwoSides.powered`](GapTypes/TwoSides.lean) combines the separate bounds. The patch calculation still needs individual cell values.

| Multiplier | First pass | Later failures | Side |
| ---: | ---: | --- | --- |
| 1 | 0 | [8, 122) | NE |
| 2–3 | 122 | | |
| 4 | 122 | [273, 357) | SW |
| 5 | 122 | [149, 357) | SW |
| ≥ 6 | 357 | | |

From offset 357 every multiple works. Exactly offsets 8 through 121 on this tail fail at every lag. The twelve [contact rows](Opposite/SwitchCorners.lean) partition the three gaps by multiplier and tip. Each [complete patch](Opposite/Patches.lean) spans the tip and the corresponding dominating mark, inclusive. A patch can contain several nonzero digits. All face blank in the later state. This is one example where no single corner works even with the rule fixed, subject to reaching the stated entrance.

```lean
import Opposite
open AtlasFrontier
#check Short18.LLLLLRRRLLL.paired_gaps
#check Short18.LLRLRRLLLLLLRL.discrepancies
#check Opposite.no_drift_selector
#check LastFailure.LLRL.pairs
#check LastFailure.LLRL.corners_miss
#check LastFailure.Switch.Approach.enter
#check LastFailure.Switch.any_lag
#check LastFailure.Switch.common
#check LastFailure.Switch.exact_patch
#check Opposite.SameRule.switches
```

## Reading the numerical files

[The survey](opposite-scan.csv) checks the later gaps previously predicted in [gap-blank.csv](gap-blank.csv), excluding initial waits. It uses actual forward motion, the reported drift signs and direct comparison at the proposed entrance. It verifies corresponding readings for the finite range it uses, along with both passing neighbours of each interruption. The scanner does not recheck the original first pass or verify unbounded translation for the whole survey.

* In [opposite-runs.csv](opposite-runs.csv) each row identifies a spelling, multiplier and physical site. Read *T* and *p* from [gap-scan.csv](gap-scan.csv). The column `first` carries forward the predicted first success offset from [gap-blank.csv](gap-blank.csv). Set *q = mp* and *A = T + first*. The columns `lo`, `stop` and `depth` give the interval and *j* in the theorem. The two digits are `left` and `right`. Summing *(stop − lo)(depth + 1)* counts all occurrences.
* In [opposite-scan.csv](opposite-scan.csv) the time bounds are offsets from *T*. Orient each axis according to its drift sign for the calculation only. In those coordinates the transverse tips are high x with low y and low x with high y. The CSV gives physical compass names. The strip is the range of *x |dy| − y |dx|* across one period in the oriented coordinates.
* `x_side`, `y_side`, `inside_strip`, `x_tip`, `y_tip`, `either_tip`, `single`, `incoming` and `both_nonzero` count starts. A tip may be in a later copy. Incoming means a blank facing a nonzero digit. Categories can overlap. `pairs` counts all unequal comparisons and `with_copies` counts them with copy multiplicity. `max_copy` is zero-based.

Every surveyed gap contains at least one tip disagreement, but only 562 of 762 do so throughout. A tip disagrees at 546,690 of 745,268 interrupted lag–start pairs. The site theorem explains why the two multiplicity counts agree after a pass. It does not imply that a transverse tip must disagree during every gap.
