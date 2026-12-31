# Five frame changes, seven first crossings

[Blank proof](PilotTwentyFour.lean) · [Margin theorem](PilotTwentyFour/Profile.lean) · [Two hidden exits](PilotTwentyFour/Hidden.lean) · [Schedule](ScheduleTwentyFour.lean) · [Verifier](verify_pilot_twenty_four.py)

For `LLRRRLLLLLLRRLRL`, the next 8,388,608 moves require five changes to the [previous replay frame](PILOT-SIXTEEN.md). They also expose a saving. The earlier proof already established that the frame had a spare tile on the east and south edges. Starting from its smallest aligned rectangle instead reveals **two more first crossings** and saves **3,178 tile slots** over the next 512 block endpoints.

Lean checks **25,165,824 moves from blank** and identifies the complete infinite tape, including zeros outside the final frame. At this checkpoint the ant faces south at (−132, −140) and reads phase 4. An independent simulation counts 116,600 nonzero cells.

## When does each tile become necessary?

The replay starts in a 352 × 368 frame. The smallest earlier rectangle on the same 16-cell tile grid is 336 × 352. Their west and north limits coincide. Initially the smaller rectangle omits x from 160 through 175 and y from −192 through −177.

A walk of length *t* writes at times 0 through *t* − 1. Each row gives the **landing** at which a new strip first becomes necessary for the following departure. Slot counts apply after that departure until the next listed landing, inclusive. Only the 512 new endpoints at multiples of 16,384 contribute to the last column.

| Landing | Heading and position | Replay slots | Least aligned slots | Endpoints |
| ---: | --- | ---: | ---: | ---: |
| Starting frame | Through 17,252,713 | 506 | 462 | 29 |
| 17,252,713 | West (−177, 68) | 529 | 484 | 7 |
| 17,371,007 | East (160, −13) | 529 | 506 | 69 |
| 18,503,910 | South (51, −177) | 529 | 529 | 118 |
| 20,437,979 | East (176, −85) | 552 | 552 | 155 |
| 22,982,141 | West (−193, 80) | 575 | 575 | 5 |
| 23,052,416 | North (8, 176) | 600 | 600 | 34 |
| 23,622,218 | South (41, −193) | 625 | 625 | 95 |

After the departure at 18,503,910 the two frames agree for the rest of the proof. At 25,165,824 every aligned frame must contain x and y from −208 through 191. The last replay frame attains this 400 × 400 minimum.

## Three sharp capacity bounds

| Allowed frame choices | Minimum total tile slots |
| --- | ---: |
| Enlarge all four edges equally from the previous replay frame | 318,142 |
| Enlarge each edge independently from that frame | 285,510 |
| Choose any rectangle with all boundary coordinates divisible by 16 | **282,332** |

The difference of 32,632 in the first two rows comes from growing only the edge that is needed. The remaining 3,178 comes from the first 105 endpoints. The table measures dense capacity with 16 × 16 tiles and half-open boundaries. Actual proof terms use sparse boards. These numbers do not predict file size or checking time.

[The reusable theorem](PilotTwentyFour/Profile.lean) `Exact.advance` takes a sharp margin test through one landing and a valid larger frame through a later time. A single coordinate at the landing forces an extra tile on the crossed side. The theorem extends the necessary and sufficient test to **every intermediate prefix**, for any word and any direction. The previous proof's coordinate limits imply that every aligned frame must contain the smaller starting rectangle. [Converting arbitrary frame choices into four margins](PilotTwentyFour/Aligned.lean) then gives the third bound, even if each frame may shift or shrink.

## Reuse and verification

[The first continuation](PilotTwentyFour/West.lean) consumes the entire preceding checkpoint by definitional equality. The [eight joined stages](PilotTwentyFour/Joined.lean) split five of 512 blocks at the predicted crossings. Of the resulting 517 pieces, 504 reference a preceding snapshot directly, eight start from separately generated boards agreeing on 3,723 nonempty tile occurrences, and five reuse 2,384 tile references under the new keys. Lean checks equality of decoded states at each enlargement.

For the two additional crossings, the stored tapes at 17,370,112 and 18,503,680 have empty strips along the relevant edges. The head and origin lie inside the reduced rectangles. The [mixed-word history theorem](PilotSixteen/Capacity.lean) then bounds earlier positions even if a visited cell has cycled to zero. [Two short guards](PilotTwentyFour/Hidden.lean) check just 895 and 230 further departures before the respective landings.

[Liam Welsh's Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) supplies the period-172 candidate with drift (2, −2). **The blank classification remains open.** The theorem `AtlasFrontier.PilotTwentyFour.prior_iff` reduces the remaining equality to reaching the proposed state at 100,384,768 in **75,218,944 more moves**, or 4,591 blocks. A [checked suffix](Bridge172/Suffix.lean) covers 8,344 moves from that proposed state to 100,393,112.

[ScheduleTwentyFour](ScheduleTwentyFour.lean) replaces only zero-based index 93 in [ScheduleSixteen](ScheduleSixteen.lean). It preserves all 866 records and windows. The [typed export](ScheduleTwentyFourExport.lean) retains the completed control and its visit theorem at index 238. The schedule now totals 156,240,186 proved prefix moves with 1,675,167,964,427 outstanding, including the 8,344 pending the join.

## Reproduce the checks

Run from `studies/atlas-cohort`. The first command checks the small margin argument and its arithmetic. The second regenerates the sources in memory and independently simulates the walk. The third adds the pilot proof and audit. The final check also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotTwentyFour.Aligned
python3 -B verify_pilot_twenty_four.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_twenty_four.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_twenty_four.py
```

The [generator](generate_pilot_twenty_four.py) proposes 534 files with 8,197 intervals of at most 1,024 moves. Within-stage sharing supplies 3,883,097 references from 60,029 tile definitions. The [checker](verify_pilot_twenty_four.py) matches all files byte for byte and compares 8,210 complete tapes at 8,198 distinct clocks. The 400 × 400 final frame has SHA-256 `423cf07a5941dcc0aacb86be3691220aaff3f4d91a8ec51c9dd4554792f5110e` when encoded one byte per phase, x increasing fastest, starting at (−208, −208).

The default pilot audit builds 541 proof modules, checks the dependencies of 8,805 theorems and runs the [typed prefix export](PilotTwentyFourExport.lean). It repeats kernel replay on 28 modules including both pieces at each split and the two guard blocks. Use `--all-modules` to repeat kernel replay throughout the new pilot. The [schedule checker](verify_schedule_twenty_four.py) audits ten further theorems and compares the previous and new exports with the one-row change.

**Numerical forecast only.** Extending to 33,554,432 moves predicts east at 27,178,147, north at 27,300,928, west at 28,522,757, south at 31,241,946 and east at 32,973,459. The predicted capacity is 352,496 slots across 512 endpoints. The ant ends at (−34, −138), facing north and reading phase 10.
