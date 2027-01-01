# Where five rectangles must spend the extra 108 slots

[Proof from blank](PilotForty.lean) · [Five crossings](PilotForty/Joined.lean) · [General capacity theorem](PilotForty/Menu.lean) · [Schedule](ScheduleForty.lean) · [Verifier](verify_pilot_forty.py)

For `LLRRRLLLLLLRRLRL`, Lean checks **41,943,040 moves from blank**. The ant faces south at (68, −52), reading phase 15. The proof gives the complete infinite tape, including zeros outside a 496 × 464 rectangle. An independent simulation counts 175,044 nonzero cells.

All five [predicted crossings](PILOT-THIRTY-TWO.md) occur. They force six different minimum rectangles over 512 block endpoints. Using all six costs **432,978 tile slots**. A limit of five raises the minimum to **433,086**, and Lean now shows where **every** optimum incurs the extra cost. It must spend 27 extra slots at each of the first four endpoints and exactly the minimum at every other endpoint. At each of the six budgets, **every optimal plan covers exactly the same cells at each endpoint**.

## First landings and departures

The [preceding proof](PilotThirtyTwo.lean) forces the starting rectangle [−224, 224) × [−224, 208) for every frame aligned to the 16-cell grid. A prefix of length *t* writes at times 0 through *t* − 1. A landing at time *t* can therefore be outside the old rectangle while that rectangle still covers every earlier departure. Each new row applies strictly **after** its landing, through the next landing inclusive.

| Landing | Heading and position | Width × height in tiles | Slots | Endpoints |
| ---: | --- | ---: | ---: | ---: |
| Starting frame | Through 33,628,949 | 28 × 27 | 756 | 4 |
| 33,628,949 | West (−225, 98) | 29 × 27 | 783 | 77 |
| 34,893,276 | North (26, 208) | 29 × 28 | 812 | 74 |
| 36,100,430 | South (63, −225) | 29 × 29 | 841 | 63 |
| 37,128,923 | East (224, −87) | 30 × 29 | 870 | 266 |
| 41,499,109 | West (−241, 104) | 31 × 29 | 899 | 28 |

Only endpoints at multiples of 16,384 strictly after 33,554,432 contribute to the last column. [The joined proof](PilotForty/Joined.lean) applies the [general first-landing theorem](PilotTwentyFour/Profile.lean) to all five exits. It gives a necessary and sufficient margin test for every intermediate prefix. At the final endpoint each aligned rectangle must contain [−256, 240) × [−240, 224). Expanding all four edges equally costs 448,400 slots, or 15,422 more than adapting each side separately.

## Why the rectangle is forced, even with excess capacity

A slot holds a 16 × 16 tile. The cost is the sum of dense rectangular capacities over the 512 endpoints. A plan may switch freely among its chosen aligned rectangles, including shifting or shrinking a frame. This cost measures geometric capacity. The actual proofs use sparse boards.

| At most this many rectangles | Capacities used by every optimum | Minimum total |
| ---: | --- | ---: |
| 1 | 899 | 460,288 |
| 2 | 870, 899 | 446,252 |
| 3 | 812, 870, 899 | 437,262 |
| 4 | 783, 812, 870, 899 | 434,913 |
| 5 | 783, 812, 841, 870, 899 | 433,086 |
| 6 | 756, 783, 812, 841, 870, 899 | **432,978** |

The [previous pilot](PILOT-THIRTY-TWO.md) established optimal totals with a bounded choice of frames. Here [`force_prices`](PilotForty/Menu.lean) takes arbitrary lists of request times and demand levels. It reduces the infinite range of possible capacities to a finite subset search and transfers **uniqueness of the price sequence** back to the original problem.

1. Round each usable capacity down to the greatest demand it covers. Discard duplicate levels and unusable capacities. The peak demand must remain. The cheapest covering offer at each endpoint gives a lower bound on actual capacity there.
2. [Lean checks every subset](PilotForty/Options.lean) of the six levels at every budget. Exactly one reduced menu minimizes the total for each budget.
3. If the original total is optimal, every individual lower bound must be an equality. A larger payment at even one endpoint would raise the sum.
4. To realize the bounds geometrically, use the nested rectangles from the first table. [`at_most` and `bounded_attained`](PilotForty.lean) prove necessity and attainability.

For five frames, [`forced_five`](PilotForty.lean) and [`first_four`](PilotForty/Options.lean) locate the entire difference at 33,570,816, 33,587,200, 33,603,584 and 33,619,968. Each requires capacity 783 under the optimal plan, while 756 would suffice at that endpoint alone. A capacity of 783 alone would allow slack on the first four endpoints. The list of five available frames removes that freedom.

[The geometric argument](PilotForty/Footprints.lean) picks one endpoint for each listed capacity where that capacity is just sufficient. At such an endpoint, increasing even one of the least margins strictly increases the area. The chosen endpoints therefore force distinct rectangles and exhaust the whole budget. The [`unique_footprints` theorem](PilotForty.lean) now gives the exact cells of the rectangle at every endpoint, regardless of how it is encoded. In particular, the first four endpoints must use the rectangle enlarged to the west, because a later endpoint forces that very rectangle.

## Reuse and remaining work

[The first continuation](PilotForty/West.lean) consumes the preceding complete checkpoint by definitional equality. Splitting five blocks at the crossings yields 517 pieces. Of these, 504 use the preceding snapshot directly, eight start from independently generated boards agreeing on 5,719 nonempty tile occurrences and five reuse 3,504 tile references under new keys. Lean checks preservation of decoded state through each enlargement.

[Liam Welsh's Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) gives the period-172 candidate with drift (2, −2). **The classification from blank remains open.** The theorem `AtlasFrontier.PilotForty.prior_iff` reduces the remaining equality to reaching the proposed state at 100,384,768 in **58,441,728 more moves**, or 3,567 blocks. A [checked suffix](Bridge172/Suffix.lean) covers another 8,344 moves from that state to 100,393,112.

[ScheduleForty](ScheduleForty.lean) replaces only zero-based index 93 of [ScheduleThirtyTwo](ScheduleThirtyTwo.lean). It preserves all 866 records and windows, including the completed control at index 238. The [typed export](ScheduleFortyExport.lean) accounts for 173,017,402 proved prefix moves with 1,675,151,187,211 outstanding, including the 8,344 pending the join.

## Reproduce the checks

Run from `studies/atlas-cohort`. The first command checks the capacity arguments independently of the long walks. The second regenerates the sources in memory and independently simulates the ant. The third adds the pilot proof and audit. The last command also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotForty.Aligned
python3 -B verify_pilot_forty.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_forty.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_forty.py
```

The [generator](generate_pilot_forty.py) proposes 534 files with 8,197 intervals of at most 1,024 moves. Within-stage sharing supplies 5,946,514 references from 62,341 tile definitions. The [checker](verify_pilot_forty.py) matches each generated file byte for byte and compares 8,210 complete tapes at 8,198 distinct clocks. The 496 × 464 final frame has SHA-256 `c9362819e54e5d151cfc7828213c9739639b048c32fe6d17b4a632f7fb71e2cf` when encoded one byte per phase, x increasing fastest, starting at (−256, −240).

The default pilot audit builds 542 proof modules, checks the dependencies of 8,804 theorems and runs the [typed prefix export](PilotFortyExport.lean). It repeats kernel replay on 27 modules, including both pieces at each split. Use `--all-modules` to repeat kernel replay throughout the new pilot. The [schedule checker](verify_schedule_forty.py) audits ten further theorems and compares the previous and new exports with the one-row change.

**Numerical forecast only.** Extending to 50,331,648 moves predicts north at 42,693,824, south at 42,700,994, east at 45,173,967, south at 46,178,434 and west at 49,911,361. Only one endpoint, 42,696,704, occurs between the first two landings. The projected optimum is 507,936 slots. Five rectangles would add 31 slots at that single endpoint. The ant ends at (−52, −2), facing north and reading phase 4.
