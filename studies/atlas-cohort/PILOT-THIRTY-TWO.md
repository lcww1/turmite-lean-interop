# How much do six rectangles save?

[Proof from blank](PilotThirtyTwo.lean) · [Crossings](PilotThirtyTwo/Joined.lean) · [Capacity search](PilotThirtyTwo/Options.lean) · [Schedule](ScheduleThirtyTwo.lean) · [Verifier](verify_pilot_thirty_two.py)

For `LLRRRLLLLLLRRLRL`, Lean checks **33,554,432 moves from blank**. The ant faces north at (−34, −138) and reads phase 10. The proof identifies the entire infinite tape, including zeros outside the final 448 × 432 rectangle. An independent simulation counts 141,932 nonzero cells.

All five crossings [predicted at the previous checkpoint](PILOT-TWENTY-FOUR.md) occur at the forecast times. Using a separate rectangle for each of the six resulting intervals gives the minimum capacity over 512 new block endpoints, **352,496 tile slots**. Five rectangles cost just **208 extra slots**. The difference comes entirely from eight endpoints between the first east and north crossings.

## First landings and the next writes

At 25,165,824 moves every aligned rectangle containing all previous departures must contain [−208, 192) on both axes. The previous replay ends in exactly this square. A prefix of length *t* writes at times 0 through *t* − 1, so a first landing outside the frame still fits the old prefix bound. Each new row applies strictly **after** the listed landing, through the next landing inclusive. The final column counts only the 512 endpoints at multiples of 16,384 after 25,165,824.

| Landing | Heading and position | Width × height in tiles | Slots | Endpoints |
| ---: | --- | ---: | ---: | ---: |
| Starting frame | Through 27,178,147 | 25 × 25 | 625 | 122 |
| 27,178,147 | East (192, −75) | 26 × 25 | 650 | 8 |
| 27,300,928 | North (8, 192) | 26 × 26 | 676 | 74 |
| 28,522,757 | West (−209, 80) | 27 × 26 | 702 | 166 |
| 31,241,946 | South (25, −209) | 27 × 27 | 729 | 106 |
| 32,973,459 | East (208, −37) | 28 × 27 | 756 | 36 |

[The joined proof](PilotThirtyTwo/Joined.lean) applies the [general first-landing theorem](PilotTwentyFour/Profile.lean) five times. This gives the least margins for **every** intermediate prefix. [Converting aligned frames into margins](PilotThirtyTwo/Aligned.lean) extends the lower bound to rectangles that may shift or shrink. At the final endpoint every such rectangle must contain [−224, 224) × [−224, 208). Growing all four edges equally from the initial square costs at least 364,592 slots, or 12,096 more than growing the required edges independently.

## A limit on distinct rectangles

A slot holds one 16 × 16 tile. The cost is the sum of dense rectangular capacities at the 512 endpoints. The proof allows arbitrary switches among the available rectangles. The replay uses sparse boards, so this cost alone makes no prediction about run time or file size.

| At most this many rectangles | An optimal choice, listed by capacity | Total slots | Saving over previous row |
| ---: | --- | ---: | ---: |
| 1 | 756 | 387,072 | |
| 2 | 702, 756 | 367,092 | 19,980 |
| 3 | 625, 702, 756 | 357,698 | 9,394 |
| 4 | 625, 702, 729, 756 | 354,836 | 2,862 |
| 5 | 625, 676, 702, 729, 756 | 352,704 | 2,132 |
| 6 | 625, 650, 676, 702, 729, 756 | **352,496** | 208 |

Why is a finite search enough? Any capacity meeting a request can be rounded down to the largest demand level it reaches. Rounding preserves every numerical request met by that choice. Duplicate levels can then be dropped. The last endpoint forces level 756. [Lean checks all 64 subsets](PilotThirtyTwo/Options.lean) and obtains lower bounds on the weighted sum, even though a capacity by itself does not guarantee containment. For attainability the six actual rectangles above are nested. Choosing the smallest listed rectangle that covers a request realizes each bound. The theorems `at_most` and `bounded_attained` in [PilotThirtyTwo](PilotThirtyTwo.lean) prove both directions for the walk. With five choices, using 676 in place of 650 for eight endpoints costs 8 × 26 = 208.

## Reuse and remaining work

[The first continuation](PilotThirtyTwo/East.lean) reuses the previous complete checkpoint by definitional equality. Splitting five of 512 blocks at the crossings gives 517 pieces. Of these, 504 use the previous snapshot directly, eight use independently generated starting boards agreeing on 4,604 nonempty tile occurrences, and five reuse 2,912 tile references under new keys. Lean checks the decoded state through each enlargement.

[Liam Welsh's Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) supplies the period-172 candidate with drift (2, −2). **The classification from blank remains open.** The theorem `AtlasFrontier.PilotThirtyTwo.prior_iff` reduces the remaining equality to reaching the proposed state at 100,384,768 in **66,830,336 more moves**, or 4,079 blocks. A [checked suffix](Bridge172/Suffix.lean) covers 8,344 moves from that state to 100,393,112.

[ScheduleThirtyTwo](ScheduleThirtyTwo.lean) replaces only zero-based index 93 in [ScheduleTwentyFour](ScheduleTwentyFour.lean). It preserves all 866 records and windows, including the completed control at index 238. The [typed export](ScheduleThirtyTwoExport.lean) now accounts for 164,628,794 proved prefix moves with 1,675,159,575,819 outstanding, including the 8,344 pending the join.

## Reproduce the checks

Run from `studies/atlas-cohort`. The first command checks the small interval and capacity arguments independently of the long walks. The second regenerates the sources in memory and independently simulates the ant. The third adds the pilot proof and audit. The last command also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotThirtyTwo.Aligned
python3 -B verify_pilot_thirty_two.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_thirty_two.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_thirty_two.py
```

The [generator](generate_pilot_thirty_two.py) proposes 534 files with 8,197 intervals of at most 1,024 moves. Within-stage sharing supplies 4,786,632 references from 60,917 tile definitions. The [checker](verify_pilot_thirty_two.py) matches every generated file byte for byte and compares 8,210 complete tapes at 8,198 distinct clocks. The final 448 × 432 frame has SHA-256 `6ef0bb7b01e025dd0e66e81e717236529213ea7bd326a0f3c9b4ba0fbe6719ad` when encoded one byte per phase, x increasing fastest, starting at (−224, −224).

The default pilot audit builds 540 proof modules, checks the dependencies of 8,796 theorems and runs the [typed prefix export](PilotThirtyTwoExport.lean). It repeats kernel replay on 25 modules, including both pieces at each split. Use `--all-modules` to repeat kernel replay throughout the new pilot. The [schedule checker](verify_schedule_thirty_two.py) audits ten further theorems and compares the previous and new exports with the one-row change.

**Numerical forecast only.** Extending to 41,943,040 moves predicts west at 33,628,949, north at 34,893,276, south at 36,100,430, east at 37,128,923 and west at 41,499,109. The projected minimum is 432,978 slots. Five rectangles would add 108 slots. The ant ends at (68, −52), facing south and reading phase 15.
