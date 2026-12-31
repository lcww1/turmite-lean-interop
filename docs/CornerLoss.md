# When does an extreme site lose its place?

[Lean source](../TurmiteInterop/CornerLoss.lean) · [Three-move example](../Tests/Loss.lean) · [Exact departure counts](ExtremeVisits.md) · [A loss from fifty cells away](../studies/atlas-cohort/SWITCH24.md)

Choose a horizontal and vertical direction. In the southeast order a competitor to $(x,y)$ needs a first coordinate at least $x$ and a second at most $y$. A tie in **one** coordinate suffices when the other inequality is strict. A site is extreme if it has been reached and no such competitor has been reached.

Time counts completed moves. A landing is already reached, even before the first departure from that cell. A competitor remains in the reached set forever. All statements here use a square ant starting north on the blank plane and a fixed choice of corner. The geometry applies even to a constant word.

## A one-step decision

Suppose the site is extreme at time $t$. Only the next head position can remove it at $t+1$. The abstract comparison in `Extreme.loss_iff` allows strict inequalities in both coordinates. The geometry of a unit step gives a sharper test.

* **At the site**, for $t>0$, `Extreme.here_iff` compares the outgoing turn with the turn forced by the corner and lattice parity. If the ant has departed here before and $t\ge 3$, `FirstChange.return_iff` says the site is lost on the next step exactly when the previous departure count equals the length of the initial run of equal letters. This statement requires a first change in the word.
* **Elsewhere**, the approach point was already reached. Consequently the step must enter a boundary row or column of the competing quadrant. It cannot land strictly beyond the site on both axes. `Extreme.away_iff` gives the converse too.

```lean
import TurmiteInterop.CornerLoss

open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner

example {w : Word} {t : Nat} {z : Cell}
    (e : Extreme true false (Reached w t) z)
    (off : pos w blank t ≠ z) :
    ¬ Extreme true false (Reached w (t+1)) z ↔
      ColumnEntry true false z (pos w blank t) (pos w blank (t+1)) ∨
      RowEntry true false z (pos w blank t) (pos w blank (t+1)) :=
  e.away_iff off
```

For a loss from elsewhere, `Extreme.parity` assigns **even landing clocks to row entries** and **odd landing clocks to column entries**. The ant alternates the axis of motion at every step. In one order two distinct sites lost from elsewhere at the same time would therefore tie in a coordinate and be comparable, which contradicts extremality. This is `Extreme.unique_remote`. It allows an additional loss at the departure site and makes no assertion about other orders.

## A small control and a longer test

With LR the head visits $(0,0),(-1,0),(-1,-1),(0,-1)$. At time two the origin is extreme for the southeast and has one departure. The third landing ties its column and displaces it. The origin remains extreme for the northeast. [Tests.Loss](../Tests/Loss.lean) checks the positive and negative cases.

For a later checkpoint, combine [the frontier certificate](ExtremeVisits.md) and `Extreme.between` with a second check immediately before loss. Count equality at the two instants excludes visits strictly before the latter instant within that interval. **Check the head there too.** A count only measures earlier departures. The [27-site study](../studies/atlas-cohort/Sweep27/Check.lean) implements this argument and separately checks the next step.

## Two losses in one step

`import TurmiteInterop.CornerReplacement` adds `Extreme.replacement` and `Extreme.all_losses`. If a landing causes a loss, the landing is a first arrival and is extreme in that same order. Otherwise a previous competitor at or beyond that landing would have displaced the lost site already.

If a loss from elsewhere is known at a positive departure time, the only possible second loss is at the departure site. The second occurs precisely when that site was extreme too and the outgoing turn differs from its forced turn. The [two simultaneous losses](../studies/atlas-cohort/Sweep27/Distant.lean) at move 14,019,719 show the bound is attained.

## All four orders together

[CornerOrders](../TurmiteInterop/CornerOrders.lean) counts pairs of an order and a site. A site dropping out of two orders counts twice. **A single step removes at most two pairs.** The two ways to attain this bound both occur on blank starts.

* When the departure point is the only site lost, it can leave either or both orders facing the step. For example, the first westward step of LR removes the origin from the northwest and southwest orders.
* Suppose instead an eastward step displaces a site elsewhere, say in the southeast order. The departure point lies directly west of the landing. The displaced site lies directly north of the landing. Thus in each of the other three orders some old point dominates the landing, which precludes a loss there. The same argument holds in all directions. Within the single possible order, at most one loss occurs away from the departure point. [Move 14,019,719](../studies/atlas-cohort/Sweep27/AllOrders.lean) attains this bound with one loss of each kind.

```lean
import TurmiteInterop.CornerOrders

open TurmiteInterop.Itinerary.Corner

#check Extreme.uncovered
#check Extreme.old_or_new
#check Extreme.only_entry
#check Extreme.unchanged
#check Extreme.only_order
#check Extreme.unique_order
#check two_losses
```

There is a further restriction after the very first move. The ant turns a quarter circle. So the point from which it entered the departure site lies one step to the left or right of the outgoing direction. It already prevents the departure site from being extreme in one of the two forward orders. This proves `Extreme.unique_order`. From move two onwards **at most one of the four orders can lose any sites on a given step**. A new landing can still enter a second frontier without displacing any site there.

A loss is a statement about membership. A frontier that loses two sites also gains the new landing, so it shrinks by **one**. If a loss is caused from elsewhere, `Extreme.unchanged` proves the other three frontiers keep exactly their previous members. A return to an already reached point cannot change any frontier. None of these statements gives a uniform bound on the sizes of the frontiers or tells us which corner will lose a site on a later step.

The two pairs supplied by `two_losses` cover the actual losses. They can coincide or include unused pairs when there are fewer than two losses. The statement also applies to the first step.
