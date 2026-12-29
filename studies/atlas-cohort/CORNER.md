# A reusable obstruction to an earlier highway rectangle

[Lean proof](Corner.lean) · [Two examples at 259](Pair259/Minimality.lean) · [An example at 223](TwelveAll.lean#L95) · [When turns determine poses](Corner/Turns.lean) · [Review](REVIEW3048.md)

**Two departures can force a rectangle to contain a site the walk never visits again.** If that site's phase disagrees with its translated copy, a full rectangle certificate may have to wait long after every observation repeats. One comparison can rule out *all* candidate periods, drifts and axis-parallel rectangles, including boxes larger than the departure hull.

Use the study in `studies/atlas-cohort`. These modules depend on the imported square-lattice semantics and rectangle lemmas. They require none of the concrete Atlas case files for the pair. They are separate from the root package.

```lean
import Corner
import Corner.Turns
import Corner.Restrict

open AtlasFrontier
#check onset_bound
#check any_event_iff
#check Rectangle.forced_corner
#check Rectangle.conflict_at_multiple
#check Rectangle.corner_bound_of_cover
#check Rectangle.corner_bound_projected
#check Rectangle.corner_bound
#check Rectangle.crop
#check TurnGeometry.turns_iff_pose
#check TurnGeometry.turn_periods
```

## How to use the obstruction

Work with the actual blank orbit. Write *X(t)* for the departure cell and *C(t,z)* for the phase at site *z* after *t* moves, before the next write. The reference lag is *p*, its drift is *d*, and *B* is its **exact** observation onset. A full observation records position, heading and phase. Use [the full rectangle predicate](Eleven/Rectangle.lean#L12-L23) based on Tim McNamara’s test. It includes a blank leading edge and blank forward translates outside the box.

1. Prove the observation equivalence at every start for the chosen *p,d*. Produce a rectangle at *E* for the same *p,d*, with *B ≤ E ≤ B+p*. A sufficiency result alone does not establish the lower bound *B*.
2. Find a site *z* with **C(B,z) ≠ C(B+p,z+d)**. The good rectangle must contain *z+d*. There is no requirement to visit either site.
3. Find departures at *a,b* with *X(a).x = z.x* and *X(b).y = z.y*. Require *E−1 ≤ a,b*. For a candidate lag *q*, require *a,b < B+q*. These strict upper bounds matter because the landing at the end of a period is excluded. The departures may coincide.
4. Apply [`corner_bound_of_cover`](Corner.lean#L67). A proposed rectangle with lag *q* at *T* implies *T ≥ E*. To quantify over all lags, discharge step 3 uniformly as below. The obstruction gives a lower bound. Existence at every later start needs a separate construction such as [delay](Twelve/Delay.lean).

For drift (1,1), [`corner_bound`](Corner.lean) handles the common arrangement *a = E−1*, *E−1 ≤ b < B+p*. The table below lists the data supplied by three proofs, all with *z = (1,−1)* and *z+d = (2,0)*.

| Rule | *p* | *B* | *E* | *a* | *b* | Phases |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [LLLLLRRLLRLL](TwelveAll.lean#L95) | 74 | 187 | 223 | 222 | 254 | 0 and 3 |
| [LLLLLLRRRRR](Pair259/Minimality.lean) | 78 | 205 | 259 | 258 | 282 | 1 and 4 |
| [LLLLLLRLRLR](Pair259/Minimality.lean) | 82 | 209 | 259 | 258 | 290 | 1 and 4 |

## Why another period cannot help

A candidate rectangle forces observation agreement for its own lag *q > 0* and drift *v*. The [onset lemma](Corner/Onset.lean) gives *T ≥ B* because translations commute and are injective. If *T < E*, both forcing departures fall in [*T*, *T+q*). Every axis-parallel box containing those departures contains the intersection *z*. The conflicting phases persist at *T* and *T+p*. Indeed the paired heads cannot read two different phases once observations agree, so neither writes at the corresponding sites. This is [persistence](Twelve/Persistence.lean).

Compare the position after *pq* moves using both translations. This gives **p v = q d**. Now propagate the *tape* by two routes.

| Route | Starting time and site | Number of periods | Final time and site |
| --- | --- | --- | --- |
| Candidate | *T*, *z* | *p* of length *q* | *T+pq*, *z+p v* |
| Known certificate | *T+p*, *z+d* | *q−1* of length *p* | *T+pq*, *z+q d* |

The second route starts at offset *T+p−E* in the good block, between zero and *p*. [Full rectangle propagation](Eleven/Rectangle.lean) applies to its tape at that offset. The endpoints coincide. The starting phases disagree. This proves [`conflict_at_multiple`](Corner.lean#L44) without assuming one lag divides the other.

### A lag bound for larger drifts

Choose an integer projection *f* with *f(k v) = k f(v)* for natural *k* and *f(d) = u > 0*. A signed coordinate suffices. Then *p f(v) = q u* makes *f(v)* a positive integer, so **p ≤ q u**. [`corner_bound_projected`](Corner.lean) discharges both coverage conditions whenever

> (*a* + 1 − *B*) *u* ≤ *p* and (*b* + 1 − *B*) *u* ≤ *p*.

The differences here are natural subtraction. For example, *p* = 180 and *d* = (2,2) guarantee *q* ≥ 90. If both departures occur in the first 90 moves after *B*, there is no need to exclude lag 90 separately. The [next candidate](REVIEW3048.md#next-candidate) illustrates the distinction. Failure of either bound is inconclusive.

The following example compiles with the premises left explicit. It illustrates how to instantiate the projection for the proposed next case. The numerical evidence does not supply the Lean hypotheses.

```lean
import Corner

open AtlasFrontier TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier

example {w : Word} {tight W : Panel} {T q : Nat} {v : Cell}
    (events : ∀ S, (∀ t, S ≤ t →
      (orbit w (t+180)).observe = translate (2,2) 1 (orbit w t).observe) ↔ 233 ≤ S)
    (good : Rectangle w 291 180 (2,2) tight)
    (bad : (orbit w 413).symbols (3,1) ≠ (orbit w 233).symbols (1,-1))
    (inside : tight.Inside (3,1))
    (x : (orbit w 290).cell.1 = 1) (y : (orbit w 302).cell.2 = -1)
    (candidate : Rectangle w T q v W) : 291 ≤ T :=
  Rectangle.corner_bound_projected (u := 2) (z := (1,-1)) (a := 290) (b := 302)
    (w := w) (d := (2,2)) (p := 180) (B := 233) Prod.fst (by simp [shift])
    rfl (by decide) events good (by simpa [shift] using bad)
    (by simpa [shift] using inside) x y (by decide) (by decide)
    (by decide) (by decide) candidate
```

## A related theorem for turn sequences

[`TurnGeometry.turns_iff_pose`](Corner/Turns.lean) needs only an eventual **nonzero positional translation** of the blank walk. For every start *T* and lag *q*, its L/R turns repeat from *T* with lag *q* if and only if some fixed displacement translates the poses at that same start and lag. The reference translation may begin later. The theorem makes no premise about agreement of the phase tapes.

Matching turns carry the two pose sequences into each other by a single translation and a possible quarter, half or three-quarter rotation. On the eventual translating tail, this rotation has to fix the nonzero drift vector. Only the identity does. Conversely, the headings at consecutive instants determine the intervening turn. The nonzero assumption matters. A walk always turning left has constant turns, while its poses do not translate at lag one.

For a reference translation whose first component is one, [`divides`](Corner/Turns.lean) shows every positional lag is a multiple of the reference period. The turn and pose equivalence and a known fixed-period turn onset then give *all* turn lags and starts via `turn_periods`. See [the pair](PairAll.lean#L58) and [the 74-step rule](TwelveAll.lean#L179).

## Reducing a rectangle

For drift (1,1), [`Rectangle.crop`](Corner/Restrict.lean) restricts a certified box to any contained panel still enclosing all its first-period departures. Away from the smaller box there are no writes during this period. Follow a northeast ray to the old blank exterior. The overlap and unchanged cells carry blankness back along the ray to the new boundary. This justifies the leading and forward conditions of the smaller certificate. The converse operation, enlarging a box, requires evidence about the added cells. See [the shared interval proof](PAIR-ALL.md).
