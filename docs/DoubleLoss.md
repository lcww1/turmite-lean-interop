# Can one landing remove two extremes twice in a row?

**Yes, but never three times.** The five-letter word `LLRLR` already gives consecutive southeast examples on moves 36 and 37. The [short Lean tests](../Tests/DoubleLoss.lean) need no Atlas data. Import [DoubleLoss](../TurmiteInterop/DoubleLoss.lean) for the general statements.

## Conventions

The ant starts facing north on the blank square lattice and turns a quarter turn at each step. Time counts completed moves. The reached set at time *t* includes the head. The departure count at a site counts visits strictly before *t*. In the northwest order, a different point displaces the site when it is at least as far north and at least as far west. Equality on one axis is enough. The other three orders use the corresponding sign changes.

`Joint w sx sy a c t` means both sites are extreme in the same order at *t* and neither is extreme at *t + 1*. Supply `a ≠ c` separately. `DoubleStep w t` includes distinctness and quantifies over the order. Both predicates use the **departure clock**. In a table of landing times, subtract one.

```lean
import TurmiteInterop.DoubleLoss
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner

example (w : Word) (t : Nat) (first : DoubleStep w t)
    (second : DoubleStep w (t+1)) : ¬ DoubleStep w (t+2) :=
  no_three w t first second

example {w : Word} {sx sy : Bool} {a c : Cell} {t i k : Nat}
    (loss : Joint w sx sy a c t) (different : a ≠ c)
    (remote : pos w blank t ≠ a) (change : FirstChange w k)
    (later : 3 ≤ t) (prior : i ≤ t) (visit : pos w blank i = a) :
    rank (pos w blank) c t = if (t+1-i)%2 = 1 then k else 0 :=
  loss.count different remote change later prior visit
```

## How to recognise a pair

Two distinct extremes have different rows and columns. The [one-step bounds](CornerLoss.md) allow only one remote displacement. Thus one extreme must be the departure. The landing is the outer corner of the rectangle spanned by the pair, taking the more extreme coordinate on each axis. Conversely that landing displaces both. One side has length one. The other side need not.

* `Extreme.together_iff` tests the next landing, given both extremes.
* `Joint.update` removes exactly these two sites and adds the landing. Use `Extreme.unchanged` with the remote loss to keep the other three orders.
* `Joint.gap` gives at least three moves from **any** prior visit to the remote site through the joint landing. Reaching the departure takes at least two moves.
* `Extreme.third_iff` handles equality. Start on one of two present extremes. The pair disappears on the third move precisely when the second landing is the other site and the third is the outer corner. A pair of consecutive steps always spans a diagonal. The first landing must be the inner corner since the first and third landings cannot coincide. The second landing revisits an old site. Both original extremes therefore survive to the losing departure.

## Reading a count from a time difference

Suppose the word is mixed. Let *k* be the first index at which its letter differs from letter zero. Take any visit at clock *i* to the remote site A and suppose the joint landing is at *t + 1*, with *t ≥ 3*. Write *g = t + 1 − i*. Then the number of earlier departures from the other site C at time *t* is

| Gap | Earlier departures at C | Reason |
| --- | ---: | --- |
| Odd | *k* | C and A have the same checkerboard parity. Only the first differing turn can displace C. |
| Even | 0 | C has the opposite parity. It cannot have departed previously and remained extreme. |

The [forced turn](ExtremeVisits.md) preserves an extreme and depends only on the order and checkerboard parity. At time *t*, A has already departed, so its preserving turn is letter zero. For an odd gap, C has the same preserving turn. Its loss requires a different letter, and the departure bound is *k*. For an even gap, the preserving turn at C differs from letter zero. The key step is `new_head` in [CornerLifetime](../TurmiteInterop/CornerLifetime.lean). At a still extreme site of this parity **there was no earlier visit**. Reading the current turn alone would only give a count below *k*.

There is also a test using **only the coordinates**. The distance from A to the landing has the same parity as the elapsed moves from any visit to A. Use the sum of the absolute coordinate differences. `Joint.distance_count` therefore gives the same table with distance in place of gap. [Twins.counts](../studies/atlas-cohort/Sweep32/Twins.lean) uses the time test on move 52 and the distance test on move 53.

The time restriction is sharp. On move three of `LLRLR`, the origin and (−1, −1) disappear together in the southeast order. The gap from the origin is three. The other site has zero earlier departures and *k* is two. See `Tests.DoubleLoss.early`.

## Two consecutive pairs fix both counts

Suppose moves *t + 1* and *t + 2* both remove two sites. The first landing is new and enters only the losing order. Since this landing is the source of the next loss, both losses use the same order. The two sources have opposite checkerboard parity, so their losing turns differ. The second source is new and reads phase zero. The first turn must therefore differ from letter zero. At an extreme, only the first differing index *k* is possible.

Thus **the two departure counts are always *k* followed by zero**. No assumption on the starting time is needed. Two distinct extremes imply a positive departure clock, and the proof uses both losses. The exceptional single loss on move three cannot start such a pair. For a constant word even two consecutive joint losses are impossible.

```lean
import TurmiteInterop.DoubleLoss
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner

example {w : Word} {t k : Nat} (change : FirstChange w k)
    (one : DoubleStep w t) (two : DoubleStep w (t+1)) :
    rank (pos w blank) (pos w blank t) t = k ∧
    rank (pos w blank) (pos w blank (t+1)) (t+1) = 0 :=
  one.counts two change
```

## Why a third pair is impossible

If there were three consecutive joint losses, the middle source would be new by the first loss. Yet `DoubleStep.change` applied to the last two losses would force a different turn there from the turn on phase zero. The contradiction applies to every word.

See [the long example](../studies/atlas-cohort/SWITCH32.md) for the complete handoff to a checked blank trajectory and for two consecutive southeast losses of the same word as the northwest example.
