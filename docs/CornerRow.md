# A moving extreme on two adjacent rows

[Lean source](../TurmiteInterop/CornerRow.lean) · [Worked example](../Tests/CornerRow.lean) · [A 77-move application](../studies/atlas-cohort/Sweep56/Row.lean)

Take all positions reached through a given clock, including the current head. A northwest extreme is a position with no other position both as far west and as far north. To update the list, it can suffice to know two old extremes and a bound on the new positions.

## A three-point example

Suppose the old set consists of (2, 1) and (0, 0). Both are northwest extremes. Add (1, 1). It replaces (2, 1) and leaves (0, 0) alone. Now add (0, 1). The new point is as far north as the old top point and as far west as the lower one. It replaces both.

```lean
import TurmiteInterop.CornerRow

open TurmiteInterop TurmiteInterop.Itinerary.Corner

#check Extreme.row_iff
#check Extreme.covered_iff
```

For a concrete client, run `lake build Tests.CornerRow` in the library. The [test](../Tests/CornerRow.lean) treats all integer columns from 0 through 2 in one proof and includes a counterexample with a wider gap.

## Using the theorem

Represent the old and enlarged sets by predicates `P Q : Cell → Prop`. The two booleans specify horizontal and vertical directions. Use `false true` for northwest. After applying `orient` to each coordinate, smaller coordinates are farther in the chosen directions.

* Give old extremes `a` and `b` with `b` one row behind `a` in the oriented vertical coordinate.
* Choose a reached point `m` on the row of `a`, between the two old columns, endpoints included.
* Show that every old point stays reached. Every new point must be covered in the chosen order by `b` or `m`. The test allows additional visits to old points.

Then `m` is extreme. Keep all the other old extremes except `a`, retaining `b` exactly while the two current columns are distinct. The statement includes the no-change case `m = a`. For the other three directions, `Extreme.covered_iff` gives an unchanged frontier whenever every new point is covered by an old one.

The spacing matters. If the old points are (2, 2), (1, 1) and (0, 0), all three are northwest extremes. Moving the top point to (1, 2) removes the middle point as well, before reaching column zero. With adjacent rows there is no intermediate integer height.

The theorem says nothing about when the ant reaches a point or how often it has visited it. The [application](../studies/atlas-cohort/SWITCH56.md) supplies the actual landings, checks the coverage conditions and handles each compass order separately.
