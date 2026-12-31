# When the head crosses an extreme site’s column

[Short account](RESULTS-SWITCH24.md) · [One-step theorem](../../docs/CornerLoss.md) · [Complete data](losses27.csv) · [Scope and verification](REVIEW-SWITCH24.md) · [Previous 22 sites](SWITCH16.md)

The word is `LLLRLLRRLLLLRRR`. Coordinates increase east and north. The ant starts at the origin, facing north, with all phases zero. At clock *t* the ant has completed *t* moves. A reached site includes the current head. The rank counts departures strictly before *t*.

## What can one step change?

In the southeast order, a site is extreme if no different reached point has greater or equal x and smaller or equal y. Reflect either axis to obtain the other orders. These are frontiers of the **whole history**, independent of the sites currently showing a nonzero phase. Losing a place in one order is permanent for that order.

If a new head displaces an extreme, it must itself be a new extreme. A step from elsewhere must enter the displaced site’s column or row. If the landing went strictly beyond the site in both coordinates, its predecessor would already have displaced it. A horizontal step enters a column and a vertical step enters a row. Hence a loss from elsewhere is a column entry on an odd landing clock and a row entry on an even one.

All the sites displaced from elsewhere in a single order on a single move must therefore tie on the same coordinate, making them comparable. At most one can exist. The [replacement theorem](../../TurmiteInterop/CornerReplacement.lean) identifies the only possible second loss and gives its turn test.

### The bound is attained

At 14,019,718 the southeast frontier includes (353, −355) and (354, 329). One step east to (354, −355) replaces exactly those two sites. It ties the former’s row and the latter’s column. The [three comparisons](Sweep27/Distant.lean) reuse the earlier 16-million proof. None needs the unproved entrance of the later highway.

| Clock of loss | Displaced site | Earlier departures | Landing | Vertical separation |
| ---: | --- | ---: | --- | ---: |
| 14,019,719 | (354, 329) | 3 | (354, −355) | 684 |
| 14,068,753 | (355, 328) | 1 | (355, −356) | 684 |
| 14,161,953 | (357, 328) | 2 | (357, −358) | 686 |

The [all-orders theorem](Sweep27/AllOrders.lean) characterises every loss at the first of these times. The sharper `Distant.update` describes the complete change in membership. The southeast removes both old sites and adds the landing, dropping in size by one. Every other frontier is unchanged. Both western orders are protected by the approach point, which lies due west of the landing. The northeast order is protected by the old site due north. In general, if a loss occurs away from the departure site, all losses must be in the same order. If there is no such loss, only the departure can drop out, in at most two orders. This proves a sharp bound of two across the four orders taken together.

Only the very first move can cost two orders a site. On a later move east, for example, the ant entered the departure point from the north or south. That previous point already rules out one of the two eastern orders for the departure point. If only the departure is lost, this leaves at most one losing order. For the proof see [Extreme.unique_order](../../TurmiteInterop/CornerOrders.lean). The table names only the displaced sites away from the departure point. The distances are witnesses, with no formal assertion of maximality.

## A complete later checkpoint

The prior sparse checkpoint was 17,276,019. [Eight stages](Switch24.lean) add 7,889,805 moves. At **25,165,824** the ant is at (−94, 78) facing north. Lean verifies all four lists against the decoded board and the full reached set. The initial run of three L turns bounds the rank at any extreme by three. Thus the displayed phase is the departure count even after a long run.

| Order | Sites | With three departures | Comparison with 16,777,216 |
| --- | ---: | ---: | --- |
| NE | 5 | 5 | All five translate by (75, 75) |
| NW | 7 | 6 | First five translate by (−43, 43) |
| SW | 3 | 3 | First two translate by (−43, −43), the last by (−53, −53) |
| SE | 12 | 11 | Last five translate by (53, −53) |

The list order is in [Frontiers](Switch24/Frontiers.lean). [Step24.translated](Switch24/Checkpoint.lean) compares site coordinates and counts exactly. There are 27 distinct sites, with no overlap between the four orders. Different translations at these two instants do not establish a translating highway.

## All first losses from the checkpoint

The [event table](Sweep27/Table.lean) contains each of the 27 sites exactly once. A further 3,970,296 moves reach the last loss. For 24 sites the ant returns and the next step displaces the site. All 24 already have three departures at the checkpoint. The only other cases are these.

| Site and order | Count | First lost at | Landing | Next visit after checkpoint |
| --- | ---: | ---: | --- | --- |
| (−246, 521) NW | 1 | 26,093,838 | (−247, 521) | None through 29,136,042 |
| (443, 394) SE | 2 | 26,110,581 | (443, 348) | 26,110,849 |
| (446, 395) SE | 3 | 27,235,247 | (446, 345) | 29,136,043 |

The one-departure site was visited at 24,797,647. The two-departure site was visited at 24,792,481 and 24,792,485, then 268 moves after loss. The three-departure site was visited at 24,792,491, 24,792,495 and 24,792,499, then 1,900,796 moves after loss. [Step24.previous](Switch24/Entries.lean) exhausts the earlier visits by rank. [Guarded replay](Sweep27/Chain.lean) excludes later visits up to the relevant landing. The endpoint of a guarded interval must be checked separately.

[Loss.sound](Sweep27/Check.lean) verifies an instant immediately before loss. The actual site and two auxiliary bounds cover the origin, head and nonzero tiles. Only the site can dominate itself among those bounds. The auxiliary points need never have been visited. The earlier list proves membership throughout the interval. Equality of ranks rules out intervening departures, and a separate comparison identifies the head at the last instant. The next step then supplies a permanent competitor.

[Losses.correct](Sweep27.lean) gives exact lifetimes, including for future times. For each row and every time from the checkpoint onward, the site is extreme in its recorded direction exactly until its loss clock, excluded. **29,136,120 is sharp.** The last surviving site, (454, 407), remains extreme at 29,136,119.

## The still conditional switch

The [original proposal](SWITCH-GUARD.md) uses a cut at 61,587,456 and a verified 769,736-move approach from supplied data. The handoff now needs 32,451,336 moves from the last loss. A matching final pose and a partial board test suffice. The predicted northeast interruption at lag 124 and southwest interruptions at lags 496 and 620 still depend on reaching that cut with those properties. The blank frontier proofs do not assume this.

## Checking the results

```lean
import Sweep27

open AtlasFrontier.SwitchGuard

#check Switch24.checkpoint
#check Switch24.census
#check Distant.pair
#check Distant.all_orders
#check Distant.update
#check Losses.remote
#check Losses.sharp
#check Losses.remaining
```

Run `python3 -B verify_switch24.py --numerical` here to regenerate the stages, compare every loss with a separate walk, build the proofs and inspect their axioms. Run `python3 -B corner_losses.py --output /new/path/corner-losses.html` for the self-contained diagrams. The [verification guide](../../docs/Verification.md) includes the full offline bundle.
