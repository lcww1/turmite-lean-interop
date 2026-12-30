# A verified blank walk through 41,943,040 moves

[Lean continuation](Mega40/LLRRRRLRRLRLRLRR.lean) · [Endpoint and partial block](Mega40.lean) · [Previous endpoint](MEGA32.md) · [Four priorities](PROGRESS.md)

After **41,943,040 moves** from blank, `LLRRRRLRRLRLRLRR` is at **(−126, −100), facing south**. Lean proves the [pose](Mega40.lean#L43-L48) and counts [135,589 nonzero cells](Mega40.lean#L213-L271) on the infinite tape. This extends the [previous proof](MEGA32.md) by 8,388,608 moves. The proposed Atlas entrance at 102,375,435 still requires **60,432,395 moves** and an entrance check.

## Four first exits

The ant writes its departure cell. Landing outside a frame ends a valid interval. The next write would be outside. For each row [`exact_horizons`](Mega40.lean#L21-L29) proves that the first *n* writes from blank fit the old frame exactly when *n* ≤ *t*.

| Old frame | First outside position | Clock *t* | Side added | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 416 × 400 | (−217, −66) | 36,090,073 | West | 217 + 807 |
| 432 × 400 | (−12, 200) | 36,399,520 | North | 416 + 608 |
| 432 × 416 | (−13, −201) | 37,139,350 | South | 918 + 106 |
| 432 × 432 | (200, −7) | 40,358,043 | East | 155 + 869 |

Each transfer adds a strip of 16 × 16 tiles. The [padding theorem](Continue/Bridge.lean) preserves the decoded state. Only the northward transfer can keep the same board under the new tile numbering. The 516 independent proof blocks end at multiples of 16,384 or at an exit.

The [512-move fallback](Mega40.lean#L355-L410) rechecks each of these four intervals on the shorter clock. The west, north and east cases introduce the midpoint after expanding. The south case introduces it before expanding. Each proof uses the same transfer and the same endpoints as the 1,024-move version. The 512-move version needs no new stored board literal.

## Stopping inside a block

The proposed entrance lies 8,203 moves into a block, 11 moves after a regular checkpoint. [`Partial.from_blank`](Mega40.lean#L273-L351) tests exactly that offset in the last block here. Starting at 41,926,656 it joins eight 1,024-move intervals to a final 11-move check. At **41,934,859** the ant is at **(−198, −17), facing west**. Every position through this landing lies inside the final frame. The proof needs no frame transfer in the block and no checkpoint beyond the stopping time. This test reuses part of the 41,943,040 moves.

The library now provides [`TurmiteInterop.ReplayCut`](../../TurmiteInterop/ReplayCut.lean). It works with any word and sparse snapshot in a frame with enough bits for every phase.

* `succeeds_iff` characterizes successful moving replay by the bounds on all departures, even if the final landing is outside.
* `cut` takes a verified segment, the bit bound and a relative clock from zero through the length of the segment. It returns a proof of successful replay to the computed checkpoint, plus both segment proofs. `suffix` also accepts a separately certified prefix with a different encoding of the same intermediate state.
* Here `Partial.both` recovers the directly computed 11-move checkpoint by cutting a 1,024-move proof. [`Partial.rejoin`](Mega40.lean#L290-L295) checks the **entire** saved trie, position and heading after the remaining 1,013 moves. Stopping one move earlier fails that check.

## Minimum endpoint representation

Four [edge witnesses and empty margins](Mega40.lean#L52-L91) force the inclusive support bounds **[−229, 206] × [−211, 207]**. Phase 15 at (0, 1) forces at least four bits. The [exact encoding criterion](Mega40.lean#L150-L161) proves those bounds and the bit condition are sufficient too.

| Constraint | Minimum dimensions | Southwest corner |
| --- | ---: | --- |
| Preserve the inherited tile alignment | 448 × 432 | (−232, −216) |
| Allow the whole tiles to shift | 448 × 432 | 182 choices |
| Allow partial edge tiles | 436 × 419 | (−229, −211) |

The minimum whole-tile frame needs 28 × 27 tile positions. [`optimal_origins`](Mega40.lean#L165-L177) uses the [placement lemmas](Mega32.lean#L165-L210) to enumerate the 13 possible west coordinates from −241 through −229 paired with the 14 south coordinates from −224 through −211. Only the current frame both attains this size and fits inside the replay frame. [`Compact`](Mega40/Compact.lean) reuses its snapshot directly.

Allowing partial tiles saves 10,852 logical cells. [`minimum` and `minimal_endpoint`](Mega40.lean#L179-L210) prove the minimum area of **182,684** cells and give a pruned snapshot. All these bounds concern representing the endpoint. Earlier visits to cells that returned to phase zero leave no mark on this support.

## Checking the result

From `studies/atlas-cohort`, run `python3 -B verify_mega40.py`. The optional `--workers 4` allows four concurrent batches of snapshot comparisons. To replay the new modules against built imports, run `LEAN_NUM_THREADS=4 lake env leanchecker --verbose TurmiteInterop.ReplayCut Mega40`. To include the full import closure, add `--fresh` to the Python command.

The [verifier](verify_mega40.py) regenerates the previous and new proof sources, rejects 21 malformed plans, checks all 8,266 direct intervals and audits axiom dependencies for 8,904 named declarations. [Negative tests](Mega40.lean#L412-L466) cover invalid encodings, transfers, interval lengths, stale and missing tiles and altered poses.

A separate Python walk starts from blank with an integer direction vector and unreduced visit counts. It finds **144,772 distinct departure sites**, including 9,183 restored to phase zero. That visit count is numerical. Lean proves the nonzero count by joining 27 adjacent bands with [`Repack.joinCount`](Repack.lean) and applying the [support enumeration](Mega4.lean). The independent walker maintains a hexadecimal encoding and checks it against a cellwise encoder at every frame change, every 65,536 moves of the extension and the final alias. Lean checks **8,272 snapshot equations at 8,267 clocks** and six frame equations.

Import `Mega40.LLRRRRLRRLRLRLRR` for the continuation alone. For the endpoint and partial block use the root module.

```lean
import Mega40

open AtlasFrontier.Mega40
open AtlasFrontier.Mega40.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check exact_horizons
#check pose
#check possible
#check optimal_origins
#check minimum
#check minimal_endpoint
#check support_count
#check Fallback.west
#check Partial.from_blank
#check Partial.no_exit
#check Partial.rejoin
#check TurmiteInterop.ReplayCut.cut
```

## Choosing checkpoint spacing

After [a slow interval in the previous run](MEGA32.md#testing-a-slow-interval), we tested a default of 1,024 moves with selective splits. The [generator](generate_mega40.py) selects 25 intervals for halves and 15 for quarters. A second walk independently checks the choices. For each original interval count one tile load at its first departure and one whenever the departure changes tile. Also track the longest consecutive run of departures in one tile.

| First matching condition | Spacing | Number of original intervals |
| --- | ---: | ---: |
| At least 135 loads or 550 consecutive departures | 256 | 15 |
| At least 125 loads or 512 consecutive departures | 512 | 25 |
| A frame exit | Split at the exit | 4 |
| Otherwise | 1,024 | 8,148 |

We chose these thresholds from the walk before timing the Lean trials. No interval selected for halves or quarters crosses a frame boundary. The 8,266 pieces give 8,270 new aligned snapshots including both sides of the four transfers. The inherited start and final alias supply the other two equations.

Across the new snapshots, 4,870,647 occupied tile slots share 59,347 new literals and 538 inherited values. Sharing reduces the data expressions from 1,309,297,458 to 183,763,660 bytes (85.96%). These figures exclude declaration headers and proof text.

The following counts include every generated Lean file in `Mega40/` for the same 8,388,608 moves. Each schedule keeps the four exits. We built and replayed the full adaptive schedule. The two fixed schedules are source-size comparisons. The fallback proofs above check the four individual exit intervals at 512.

| Schedule | Direct checks | Shared bytes | Block bytes | Other generated bytes | Total bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 512 | 16,388 | 17,532,350 | 341,970,696 | 34,767 | 359,537,813 |
| 1,024 | 8,196 | 17,509,361 | 167,561,759 | 34,767 | 185,105,887 |
| Adaptive | 8,266 | 17,509,851 | 169,027,611 | 34,767 | 186,572,229 |

The adaptive schedule saves **48.11%** of the source relative to 512. Compared with a uniform 1,024 it adds 70 direct checks and 1,466,342 bytes (0.79%). The generated modules produced 1,660,320,144 bytes of `.olean` files on the M5 Pro under Lean 4.37.1. That includes 161,197,520 shared bytes and 1,498,775,136 bytes for the blocks.

## Matched split trials

The [benchmark](benchmark_mega40.py) uses every interval selected for halves or quarters, all in the new extension. For each pair the same 1,024 moves from the same start must reach the same complete final snapshot in Lean. The trial source imports [`Mega40.Shared`](Mega40/Shared.lean), retains the required snapshots and tile names and inlines single-use local literals. A fresh process compiles each trial, then a second process runs `leanchecker` on the trial module. Measurements include startup and importing the shared data. They exclude generating the trial and building its imports.

After one warm-up per spacing, we ran 95 trials on an Apple M2 with one Lean thread, then repeated the list in reverse order. The trials rotate the order of spacings across intervals. Each elapsed time combines compilation and replay. The process peaks below measure resident memory during each phase separately. Other jobs shared the machine. Recorded one-minute load ranged from 8.03 to 45.30 with median 14.47.

The table reports medians. Each elapsed change is the median percentage change relative to the 1,024-move trial for the **same interval in the same round**. A negative value means a shorter time. The two rounds reuse the same 40 intervals.

| Cases | Spacing | Source KiB | Compile s | Replay s | Compile peak MiB | Replay peak MiB | Elapsed change | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 25 selected for halves | 1,024 | 42.9 | 2.220 | 6.024 | 582.2 | 467.9 | — | — |
| 25 selected for halves | 512 | 63.7 | 2.421 | 5.675 | 537.7 | 410.9 | −0.71% | 28/50 |
| 15 selected for quarters | 1,024 | 42.5 | 2.108 | 5.730 | 561.1 | 442.6 | — | — |
| 15 selected for quarters | 512 | 62.0 | 2.268 | 5.764 | 526.7 | 401.6 | +3.96% | 12/30 |
| 15 selected for quarters | 256 | 101.0 | 2.663 | 5.672 | 495.7 | 369.9 | +9.95% | 10/30 |

**Every shorter spacing reduced both compiler and replay peak memory** compared with 1,024 in all 110 paired comparisons. On the 15 intervals selected for quarters, the median paired decreases at 256 were 11.32% and 17.13% respectively. The same spacing increased elapsed time by 9.95% and source by 143.07%. On the 25 intervals selected for halves, the elapsed change at 512 reversed direction between rounds (+2.15%, then −3.52%).

For the next extension, start at **1,024**, retain each exit and use 512 or 256 when memory limits or repeated slow checks justify the extra snapshots. The thresholds tested here identified intervals where smaller checkpoints reduced memory. These trials give little reason to expect faster verification from those thresholds. They measure individual intervals under shared load and leave full-campaign timing and the best policy for other trajectories open.

[Raw timing records](mega40-spacing.csv) include wall and CPU times, peak resident bytes, compiled size, load and the hashes of the source block, shared file and actual trial. From `studies/atlas-cohort`, the following commands check the ledger and regenerate the three source-size comparisons without overwriting the production proofs.

```bash
python3 -B benchmark_mega40.py
python3 -B benchmark_mega40.py --sizes
```

To repeat the timed trials on macOS or Linux, use a fresh results file.

```bash
lake build Mega40.Shared
trials=$(mktemp)
lake env python3 -B benchmark_mega40.py --run > "$trials"
python3 -B benchmark_mega40.py --csv "$trials"
```
