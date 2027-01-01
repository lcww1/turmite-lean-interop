# Two groups of losses and the interval between them

**Update.** The [complete blank replay](RESULTS-SWITCH56.md) now supplies the entrance for the period-124 switch. This page records the earlier stage.

[Research note](RESULTS-SWITCH48.md) · [Reusable interval proof](../../docs/CornerInterval.md) · [First losses](Sweep48/Core.lean) · [All changes](Sweep48/Gap.lean) · [Lifetimes](Sweep48.lean) · [Audit](REVIEW-SWITCH48.md)

## The question

Take the blank `LLLRLLRRLLLLRRR` walk, facing north. Use the positions through move $t$ inclusive to compute the northeast, northwest, southwest and southeast Pareto frontiers. Ranks count departures **strictly before** $t$. They need not be constant while a site is extreme. We count a loss on the landing that first makes a site cease to be extreme in its specified order.

A list of loss times for the sites at one checkpoint leaves a question open. What becomes of sites that enter those frontiers *after* the checkpoint?

## First losses

The [incoming proof](Switch48.lean) joins the previous endpoint at 44,072,756 to **50,331,648**. The head is at (168, 566), facing north. The [lists](Switch48/Frontiers.lean) contain 5 northeast, 7 northwest, 3 southwest and 16 southeast sites. All are distinct and each has three earlier departures. In [the census](Sweep48/Census.lean) the equivalence is between a record in the table and the corresponding direction, site and rank on the actual walk.

[The table](losses48.csv) gives the first loss of every one of these sites. No two of the 31 original sites disappear together. On sixteen of those landings a second site also loses its place. We check that these 47 sites are distinct. The proof concerns those 31 selected times. Other losses occur between them.

At each of these landings, the [four reads](Sweep48/Check.lean) beginning four moves beforehand are 0, 0, 3, 3 for a double loss and 3, 0, 3, 3 for a single loss. The [local proof](Sweep48/Local.lean) takes the census clock and the function choosing candidate blocker witnesses as parameters. It also checks the ray condition. In 12 cases the blocker was visited six moves before the loss and in three cases fourteen moves before. These are witnessed visits. The [previous counterexample](RESULTS-SWITCH40.md) rules out treating those four reads as a universal decision procedure.

### What survives translation?

Rotate the previous list so that its last three rows come first. In each matched pair of rows, translate the original site, the landing and the complete set of sites displaced on that landing. The [comparison](Sweep48/Compare.lean) proves the same pair or single in the same order on the new walk segment. The translation goes diagonally outward in that order.

| Rows in time order at this checkpoint | Outward shift on each axis | Loss times |
| --- | ---: | ---: |
| 1–3 | 14 | 50,332,095–50,334,568 |
| 4–17 | 12 | 50,334,832–50,352,142 |
| 18–31 | 15 | 52,330,140–52,332,729 |

As a separate check, [`Loss48.pattern`](Sweep48.lean) orders the rows by increasing $x$ within each corner and compares the number of displaced sites at every index. Three southeast blocker delays differ between the tables. The shifts and elapsed times vary. No periodicity of the whole walk follows.

## All changes between landings 17 and 18

For $50{,}352{,}142 \le t < 52{,}330{,}140$, exactly the last 14 rows of the original census remain extreme. For **changes** use the open interval, so both $t-1$ and $t$ belong to this range. The separation of 1,977,998 leaves 1,977,997 intervening moves.

The [formula](Sweep48/Positions.lean) gives all four lists at every such $t$. The [proof](Sweep48/Interval.lean) uses the following six inclusive interval tests. A site must be visible at the earlier time. At the later time, the list must cover all visible positions, including the origin and the head. The [library theorem](../../TurmiteInterop/CornerInterval.lean) supplies the full reached-set result. We need no guesses about erased marks.

| Order | From | Through |
| --- | ---: | ---: |
| Northeast and southwest, separately | 50,352,142 | 52,330,139 |
| Northwest before entry | 50,352,142 | 51,667,422 |
| Northwest after entry | 51,667,423 | 52,330,139 |
| Southeast before the first replacement | 50,352,142 | 50,352,142 |
| Southeast after the first replacement | 50,352,143 | 52,330,091 |

The [last 48 moves checked for the southeast order](Sweep48/Trail.lean) cover landings **52,330,092 through 52,330,139**. For each move, insert the actual next head into the previous list and check the resulting list. This includes both the southeast entry and its loss one move later. [Taking differences](Sweep48/Changes.lean) gives [ten events](changes48.csv). The equivalence in `Gap48.change_iff` rules out omitted changes. The position lists are duplicate-free even across orders. Their total size increases from 31 to 32 to 33. None of the eight displaced sites belongs to the original census.

## One move and 669,636 moves

Both unopposed entrants have exact lifetimes over **all natural times**. The southeast site (488, 294) is extreme only at 52,330,092. The northwest site (−290, 581) is extreme from 51,667,423 through 52,337,058 inclusive. To locate that last instant, [continue the replay](Sweep48/Double.lean) for 4,330 moves beyond the final original loss at 52,332,729.

Two successive northwest landings remove two sites each. At each landing, count earlier departures separately at the remote site and at the source, just before the step. The two pairs of counts are (1, 3) and (2, 0). The zero belongs to the newly reached source (−289, 623). At the second landing the targeted northwest site lies 42 cells below the new position. The new position covers it at equal $x$. Its time as a northwest extreme is exactly $52{,}337{,}059 - 51{,}667{,}423 = 669{,}636$ moves. An extreme lost in this growing set can never return in the same order.

[`Gap48.last_two`](Sweep48.lean) gives an equivalence over every site and every order. This excludes any other loss on those two moves. The general `Gap48.middle_lifetime` proves that between consecutive double losses the intervening head is extreme in their common order at just that instant. In this case `Gap48.middle` identifies that site as (−289, 623).

## Where the blank proof stops

The [last checkpoint](Sweep48.lean) is (−290, 623), facing west at 52,337,059. The proposed input of the verified final segment is at 61,587,456. From the target checkpoint, the last original loss and the final pair respectively, the outstanding lengths are 11,255,808, 9,254,727 and **9,250,397** moves.

The exposed theorems distinguish the remaining obligations. `Gap48.remaining` gives an equivalence with the clean path and input conditions. `Gap48.join_tail` accepts a segment ending at *any* snapshot passing the [probe](SwitchGuard/Narrow.lean). `Gap48.candidate` gives a sufficient route using the specified proposed snapshot. A prefix theorem alone gives no conclusion about the two later rectangle interruptions.

## Reproduction

In `studies/atlas-cohort` with the pinned toolchain, the following runs the independent simulation, source regeneration, build and axiom checks. The option `--replay` additionally replays the new study modules against built imports. Use `--fresh` instead to include the whole imported proof chain. Both long checks are expensive.

```sh
LEAN_NUM_THREADS=2 python3 -Bu verify_switch48.py --numerical --replay
python3 -B forecast_switch.py
python3 -B switch48.py --output switch48.html
python3 -B ray_losses.py --output ray-losses.html
python3 -B explore_1300.py --output paths348.html
```

For an inexpensive first check, run `lake build Sweep48.Changes`. This tests the differences of the proposed lists. It does not identify them with the walk. See the [small library test](../../docs/CornerInterval.md#reproduction) for an example from blank.

```lean
import Sweep48

open AtlasFrontier.SwitchGuard

#check Switch48.checkpoint
#check Loss48.exact_losses
#check Loss48.pattern
#check Loss48.same_losses
#check Loss48.survivors
#check Gap48.throughout
#check Gap48.change_iff
#check Gap48.lifetimes
#check Gap48.consecutive
#check Gap48.last_two
#check Gap48.middle_lifetime
#check Gap48.remaining
```
