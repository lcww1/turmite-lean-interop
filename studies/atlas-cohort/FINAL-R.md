# One more R and the delay of a highway rectangle

[Interactive replay](final-r.html) · [Lean statements](FinalR.lean) · [Lag reduction](Corner/Reduction.lean) · [Boundary case](FinalR/LLR.lean) · [Review and sources](REVIEW12396.md)

**Two primitive rules with the same first 124 turns have rectangle delays of 21 and 0.** Both answers hold when we allow any positive lag, drift or axis-aligned panel. For the three-letter rule `LLR`, taking a multiple can actually delay the first successful rectangle. Even at the least lag, success can be temporary.

## Which clock?

Start at the origin on the blank square lattice, facing north. East and north are positive. At clock *t*, exactly *t* moves are complete. Read the old phase, turn according to its zero-based letter, advance the phase cyclically, and move. The **pose** is the position and incoming heading. A **full observation** adds the old phase.

For a lag *p* and displacement *d*, each trajectory clock below is the earliest time from which the indicated equality holds forever, comparing *t* with *t + p* and translating positions by *d*. The **rectangle** column asks for the earliest start at which a full rectangle certificate exists. The delay is the difference from the full observation clock.

| Rule | Least lag | Drift | Position | Pose and turns | Observation | Rectangle | Delay |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| `LLRRRLRLLRLLLRR` | 326 | (7, −7) | 333 | 334 | 334 | 355 | **21** |
| `LLRRRLRLLRLLLRRR` | 386 | (−7, −7) | 274 | 275 | 275 | 275 | **0** |

[Lean proves](FinalR.lean) that in each row the only possible positive lags and displacements are (*mp*, *md*) with *m* a positive integer. Relative turns have exactly the positive multiple lags, without a displacement parameter. For **each** allowed multiple, all starts at or after the indicated clock work and every earlier start fails. Both words are primitive, meaning neither is a proper power. Both are flexible in the separate [classification of other initial tapes following this same path](Frontier/Classification.lean). All times here concern the blank walk.

## The first difference

Appending a letter can change a write before it changes a turn. At 120 both ants read phase 14 at the origin and turn right. The 15-letter rule writes 0 and the 16-letter rule writes 15. The tapes first differ at 121. Observations and relative turns agree for every departure with *t* < 124. At 124 both face south at the origin. One reads 0 and turns left to (1, 0). The other reads 15 and turns right to (−1, 0).

[The coupling lemma](FinalR/Prefix.lean) applies to any suffix. If the extended walk has read only phases below the original length through all departures before *T*, then at *T* the poses agree and each original phase is the extended phase reduced modulo the original length. The induction uses identical turns at each earlier departure. In particular, the poses agree at the first departure that can read a new phase. Its turn can already differ. This explains the common prefix. It does not predict the later highways.

## Why the shorter rule waits

We use [Tim McNamara’s translated-cycler criterion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). The [formal predicate](Eleven/Rectangle.lean) covers the departure cells in the half-open block [*T*, *T + p*). The final landing need not be covered. Require the translated end pose, agreement on the overlap, blank leading cells, and a blank tape at *T* on the parts of all forward translates outside the rectangle. This last requirement concerns an infinite strip. Checking only the next panel can miss an old mark.

At 334 the shorter walk already repeats everything the head observes. But the 13 × 12 departure box has two disagreements, at (1, −1) and (1, −2). The second suffices.

* At 334 the phase at (1, −2) is 8. At 660 the phase at its translated copy (8, −9) is 7.
* Synchronized reads and writes preserve this disagreement. A departure at that site would force equal phases, so the head never needs the site on the translating tail.
* Every start from 334 through 354 includes departures 354 at (1, −5) and 452 at (4, −2). Any enclosing rectangle contains the intersection of their column and row.

At 355 column 1 leaves the block. The rectangle [2, 13] × [−12, −2] passes. The longer rule already passes at 275 on [−11, −2] × [−11, −1]. These are inclusive integer coordinates. In each case the proof checks a forward quadrant with blank exterior, which suffices for all later starts and multiples. [See the two certificates and obstruction](FinalR/Onset.lean).

## Why a longer lag cannot rescue a failed box

**Lag reduction.** Suppose the blank walk’s full observations translate from *T* with positive lag *p* and nonzero drift *d*. If any full rectangle at *T* works for (*mp*, *md*), *m* ≥ 1, the tight bounding box of the first *p* departures works at *T* for (*p*, *d*).

Let *U* be that box and *W* the proposed larger-lag rectangle. The latter covers every *U + jd* for 0 ≤ *j* < *m*, since it contains all the corresponding departures. Division with remainder shows that the forward translates of *W* by *md* cover the entire forward sweep of *U* by *d*.

For any site *z* of that sweep, move *z* and *z + d* forward by *kmd* until both phases, respectively at *T* and *T + p*, are zero. Such a *k* exists by finite support. Synchronized writes preserve this equality up to the comparison at *T + kmp* and *T + kmp + p*. [Rectangle propagation](Eleven/Rectangle.lean) at offsets 0 and *p* identifies these phases with the original pair at *z* and *z + d*. This works on the whole sweep, including sites outside *W* but within its forward sweep.

Consequently all pairs on the sweep agree. Once a ray leaves *U* it cannot re-enter a rectangle. No cell there was written in the block, so the equality forces the phases along the remaining ray to be constant, hence zero by finite support. This gives the leading and ahead conditions. See [`reduce_lag`](Corner/Reduction.lean) and [`of_region`](Corner/Region.lean).

The hypothesis about translating observations is essential to the argument. A long certificate alone does not establish the shorter period. For the pair, [`Classified.allowed`](FinalR/Clock.lean) uses the library’s [least-lag theorem](../../TurmiteInterop/PathSpectrum.lean) to identify all possible lags. Tail cancellation then forces the observation threshold independently of the proposed lag. Only then do we reduce the rectangle.

## What eventually holds for every translating blank walk

**Divisibility.** On the observation tail, let *S*(*m*) denote the successful starts for (*mp*, *md*). If *n* divides *m*, then *S*(*m*) ⊆ *S*(*n*). Apply lag reduction with the *n*-block observation translation as the reference. This is an order by divisibility. The proof makes no comparison between, for example, 2 and 3.

**Permanent success.** For a positive lag *p* and a nonzero displacement *d*, eventual full observation translation on the blank walk is equivalent to the existence of one clock after which every start works for every positive multiple. If observations translate from *T*, one sufficient clock is

$$E = T + 2p(T+p).$$

Choose an axis and sign so the drift advances by at least one on that coordinate. Because the ant travels one unit per move, the half-plane of signed coordinate at least *T + p* has no earlier writes at either *T* or *T + p*. For each cell in that half-plane, its phase at *T* and the phase of its translated copy at *T + p* are therefore both zero. Synchronized writes preserve their equality. Iterating this comparison gives phase equality for any number of periods.

During the original block, every departure has signed coordinate at least −(*T + p*). After 2(*T + p*) periods, all subsequent departures lie in the half-plane. So does the whole bounding box of any finite block of such departures. The same finite-support argument as in lag reduction supplies the leading and ahead conditions. The reverse implication follows from a one-period certificate.

See [`divisor`, `permanent` and `permanent_iff`](Corner/Permanent.lean). The bound is uniform in the multiplier and intentionally loose. It gives a finite horizon for a search over starts **at a given lag**. It makes no assertion about which rules reach translating observations, or when. For the two longer rules the sharper [`Translation.Join.rectangles`](FinalR/Onset.lean) combines an exact one-period obstruction with a good panel and region to identify the exact clocks.

## A first success can disappear

Suppose a panel passes at *E* and belongs to a region closed under forward shifts and bounding boxes. Require every site of the region outside the panel to be blank at *E* and to stay outside the panel under forward shifts. The [region theorem](Corner/Reduction.lean) then gives a certificate on the tight departure box of every such block. The two quadrants used above are respectively *x* ≥ 2, *y* ≤ −2 and *x* ≤ −2, *y* ≤ −1.

Without further hypotheses the converse to lag reduction fails. Consider the known primitive highway **LLR**, with least lag 18 and drift (−1, −1). Positions translate from 38 and full observations from 39. [Lean classifies every rectangle start](FinalR/LLR.lean).

| Lag | Drift | All successful start clocks |
| --- | --- | --- |
| 18 | (−1, −1) | 39–51 inclusive, then every *T* ≥ 56 |
| 18*m* for *m* ≥ 2 | (−*m*, −*m*) | Every *T* ≥ 56 |
| Any other lag or drift | | None |

At 39 a phase-2 mark at (−1, −1) disagrees with phase 0 at (−2, −2) at 57. The rectangle [0, 2] × [−4, −1] works at every start from 39 to 51 at lag 18. Its covered region omits the offending half-row. When the block contains both departure 55 at (2, −1) and departure 69 at (−1, −2), the rectangle must include the mark. This happens from 52 to 55 at lag 18 and from 39 to 55 at every larger multiple. The [corner obstruction](Corner.lean) carries the conflict to a common multiple, using the good box [−2, 2] × [−4, −2] at 56. The quadrant *x* ≤ 2, *y* ≤ −2 now suffices forever.

Thus the first success at lag 18 is 39. The **first permanent success** is 56. Recording only the first successful start would hide four later failures. A passing certificate still proves the infinite trajectory even when a fresh rectangle test fails at a later clock.

## Attribution and scope

The [Langton’s Ant Project](https://langtonsant.es/) reported the two long rules. The [Atlas records for 15 letters](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/15/LLRRRLRLLRLLLRR.md) and [16 letters](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/16/LLRRRLRLLRLLLRRR.md) already describe their periods, drifts and observation clocks. Gajardo, Lutfalla and Rao describe the 18-step LLR highway in [Remark 2](https://arxiv.org/pdf/2409.10124#page=11). Our [earlier LLR classification](../primitive-highways/Note.md) concerns changing the initial tape.

McNamara formulated the rectangle test used here and explicitly studied the difference between [the full strip and the cells actually read](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/), building on Hao Ke and Atharva Jillhewar. Our contribution is the precise all-lag comparison for these examples, lag reduction, the uniform bound for permanent success and the disconnected set of successful starts for LLR. We found no prior statement of these exact results in the [sources checked](REVIEW12396.md). Historical priority remains open. This pair gives no general rule for predicting a delay from a final R.

## Reuse and verification

In the [optional Atlas study](../../docs/Verification.md), run `lake build FinalR`. Import `Corner.Permanent` for the general results without the examples. The names below work with `import FinalR`.

```lean
import FinalR
open AtlasFrontier AtlasFrontier.FinalR
#check Rectangle.reduce_lag
#check Rectangle.region_hull
#check Rectangle.divisor
#check Rectangle.permanent_iff
#check contrast
#check short.mirror
#check LLR.rectangles

example : ¬ ∃ U, Rectangle Short.band.word 354 652 (14,-14) U :=
  fun h => (by decide : ¬ 355 ≤ 354) ((short.rectangles _ _ _).mp h).1

example : ∃ U, Rectangle Long.band.word 275 772 (-14,-14) U :=
  (long.rectangles _ _ _).mpr ⟨by decide,2,by decide,rfl,rfl⟩
```

Run `python3 -B verify_final_r.py --fresh` from this directory. To repeat the independent comparison, add `--mcnamara /path/to/turmite-autoresearch` with revision `a9dfa4db41fd804621538207b652c955bd8db982` available. The verifier checks the archived script’s digest before executing it on our own inputs. The HTML viewer runs its own finite simulation offline.
