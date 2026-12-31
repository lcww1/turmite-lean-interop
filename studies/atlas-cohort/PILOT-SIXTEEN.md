# A west exit hides a later north exit

[Blank proof](PilotSixteen.lean) · [Two boundaries](PilotSixteen/Joined.lean) · [Schedule](ScheduleSixteen.lean) · [Verifier](verify_pilot_sixteen.py)

For `LLRRRLLLLLLRRLRL`, the ant first leaves the [previous 320 × 336 frame](PILOT-EIGHT.md) at **12,247,105**, facing west at (−161, 84). Extending all four edges at once conceals another crossing. If only the west edge moves, the ant first leaves through the north edge at **15,566,608**, facing north at (−22, 160).

Lean checks the walk from blank through **16,777,216 moves**. The ant faces north at (−114, 2) and reads phase 13. The theorem `AtlasFrontier.PilotSixteen.reached` identifies the entire tape, including zeros outside the final replay frame. A separate simulation counts 90,876 nonzero cells.

## Which margins are necessary?

Each margin adds whole tiles of 16 cells to the previous frame, which contains x from −160 through 159 and y from −176 through 159. A prefix of length *n* writes at times 0 through *n* − 1. The first landing outside a frame is allowed at time *n*. Its next departure needs the extra margin.

| Prefix length | Least extra margins | Frame in cells | New block endpoints | Tile slots each |
| --- | --- | ---: | ---: | ---: |
| Through 12,247,105 | None | 320 × 336 | 235 | 420 |
| 12,247,106 through 15,566,608 | West | 336 × 336 | 203 | 441 |
| 15,566,609 through 16,777,216 | West and north | 336 × 352 | 74 | 462 |

[The margin theorem](PilotSixteen/Margins.lean) gives a necessary and sufficient test for every prefix length and all four margins. The smallest choice at each length is unique. Over the 512 new block endpoints, choosing margins independently requires **222,411 tile slots**. Symmetric growth requires at least **238,862**, an excess of 16,451. Using the final 352 × 368 frame throughout requires 259,072. These sums measure dense capacity at 16,384-move intervals. The replay actually uses sparse boards and symmetric growth. Runtime and proof size can behave differently.

[The exact frame theorem](PilotSixteen.lean) also allows arbitrary rectangular frames. At 16,777,216 a frame holds all departures if and only if it contains x from −174 through 154 and y from −176 through 164. This gives dimensions **329 × 341** in cells, or **336 × 352** if both dimensions must be multiples of 16. The latter minimum is attained by adding just the west and north tiles.

## Reusing the earlier proof

* [The west crossing](PilotSixteen/West.lean) joins the complete state at 8,388,608 to eight new stages. Splitting one physical block into 8,257 and 8,127 moves lets the new frame take over immediately after the landing. All 358 nonempty tile references are reused at their shifted keys. Lean checks equality of the decoded infinite states.
* [The north crossing](PilotSixteen/North.lean) reuses the checkpoint at 15,565,824. Its northern strip is empty, and the origin and head both lie below it. A [general result for mixed turn words](PilotSixteen/Capacity.lean) derives the same rectangular bound for all earlier positions using the [corner history theorem](../../TurmiteInterop/CornerHistory.lean). This accounts for cells that may have cycled back to zero. Checking just 784 further departures establishes the first north landing.
* [The final tape](PilotSixteen/Bounds.lean) has four empty margins and four nonzero boundary witnesses. These give the exact support bounds. The same history argument bounds the whole walk, and a nonzero cell from blank must have been written.

Across 513 block pieces, 504 use a preceding snapshot directly, eight independent stage starts agree with 2,840 nonempty tiles in total, and one piece uses the shifted keys. The [generator](generate_pilot_sixteen.py) gives 8,193 replay intervals of at most 1,024 moves. Sharing tile values within stages supplies 2,972,493 references from 58,897 definitions.

## What remains open?

[Liam Welsh's Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) supplies the period-172 candidate with drift (2, −2). **The blank classification remains open.** The theorem `prior_iff` reduces the outstanding equality to 83,607,552 moves, or 5,103 blocks of 16,384, from the new checkpoint to the proposed state at 100,384,768. The [checked suffix](Bridge172/Suffix.lean) covers another 8,344 moves to the proposed entrance at 100,393,112, conditional on that equality.

[ScheduleSixteen](ScheduleSixteen.lean) changes only zero-based index 93 in [ScheduleEight](ScheduleEight.lean). Its [typed export](ScheduleSixteenExport.lean) retains the classification and visit theorem for the completed control at index 238. All 866 records retain their windows. The schedule totals 147,851,578 proved prefix moves with 1,675,176,353,035 outstanding, counting the 8,344 until the join is established.

## Reproduce the checks

Run from `studies/atlas-cohort` with the pinned toolchain. The first command checks only the source and numerical replay. The second builds the reusable margin argument without the long walk. The third checks the entire pilot. The last is a separate release check that imports the much larger [completed control](MEGA100.md).

```sh
python3 -B verify_pilot_sixteen.py --replay-only --forecast
LEAN_NUM_THREADS=2 lake build PilotSixteen.Margins
LEAN_NUM_THREADS=2 python3 -B verify_pilot_sixteen.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_sixteen.py
```

The verifier regenerates 530 files byte for byte. An independent flat-array walk compares 8,202 full tapes at 8,194 distinct times, including both sides of the enlargement. The final 352 × 368 frame has SHA-256 `11d885a93b65c747b4210302b1d64b5c6289ab58dbdd7b26c4a0d72bc6e76323` with one byte per phase, x increasing fastest, starting at (−176, −192).

The pilot check builds all 537 new proof modules, audits 8,766 theorem dependencies and checks the [typed prefix export](PilotSixteenExport.lean). It repeats kernel replay on 19 modules, including both pieces at the west crossing and the block containing the north crossing. Use `--all-modules` to repeat kernel replay on every new pilot module. The [schedule checker](verify_schedule_sixteen.py) audits ten further theorems and compares the old and new exports with the single replacement.

**Numerical forecast only.** Continuing with symmetric growth to 25,165,824 predicts west exits at 17,252,713 and 22,982,141. At the end the ant faces south at (−132, −140) and reads phase 4. Growing each edge separately from the 352 × 368 frame predicts **five crossings on all four sides**. In addition to the two west exits, the scan finds east at 20,437,979, north at 23,052,416 and south at 23,622,218. This gives 285,510 tile slots over 512 endpoints, compared with 318,142 under symmetric growth. The next proof could test this forecast by splitting at all five crossings.
