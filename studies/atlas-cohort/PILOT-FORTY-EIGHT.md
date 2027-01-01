# When a block endpoint costs 31 extra slots

[Proof from blank](PilotFortyEight.lean) · [Two close exits](PilotFortyEight/North.lean) · [Offset argument](PilotFortyEight/Offsets.lean) · [Penalty](PilotFortyEight/Penalty.lean) · [Schedule](ScheduleFortyEight.lean) · [Verifier](verify_pilot_forty_eight.py)

For `LLRRRLLLLLLRRLRL`, Lean verifies **50,331,648 moves from blank**. The ant faces north at (−52, −2) and reads phase 4. The proof gives the complete infinite tape, including zeros outside the final 528 × 512 rectangle. An independent simulation counts 201,858 nonzero cells.

All five [forecast crossings](PILOT-FORTY.md) occur. On the original schedule the 512 new block endpoints require **507,936 tile slots**. Limiting the choice to five rectangles raises the minimum to **507,967**. Every optimum must spend the extra 31 slots at exactly one endpoint, **42,696,704**.

Why just one? The ant first leaves through the north edge, then reaches the opposite edge only 7,170 moves later. The original schedule samples this short interval once. Shifting the sample times can miss the interval completely. Lean verifies that the penalty occurs at **7,170 of the 16,384 possible offsets**. The other 9,214 offsets allow five rectangles to attain the unrestricted minimum.

## What the walk forces

The [preceding proof](PilotForty.lean) forces [−256, 240) × [−240, 224) as the least starting rectangle with boundaries on the 16-cell grid. A prefix of length *t* writes at times 0 through *t* − 1. A landing outside the current rectangle forces expansion for the **next departure**. Each new row applies strictly after its landing, through the next landing inclusive.

| Landing | Heading and position | Width × height in tiles | Slots | Original endpoints |
| ---: | --- | ---: | ---: | ---: |
| Starting frame | Through 42,693,824 | 31 × 29 | 899 | 45 |
| 42,693,824 | North (56, 224) | 31 × 30 | 930 | 1 |
| 42,700,994 | South (49, −241) | 31 × 31 | 961 | 151 |
| 45,173,967 | East (240, −97) | 32 × 31 | 992 | 61 |
| 46,178,434 | South (55, −257) | 32 × 32 | 1,024 | 228 |
| 49,911,361 | West (−257, 34) | 33 × 32 | 1,056 | 26 |

[The eight joined stages](PilotFortyEight/Joined.lean) reuse the [first-landing theorem](PilotTwentyFour/Profile.lean) to characterize the least margins at every intermediate prefix. At 50,331,648 each aligned rectangle must contain [−272, 256) × [−272, 240). Expanding all four sides equally costs at least 551,724 slots on the original schedule, or 43,788 more than adapting the sides independently.

A slot holds a 16 × 16 tile. Cost means the sum of dense rectangular capacities across the sampled prefixes. Each rectangle covers all earlier departures from blank. Frame choices may shift, shrink or repeat freely. The actual proofs use sparse boards. Geometric capacity alone does not measure their checking time or disk use.

## What the sample times change

For offset *d* from 1 to 16,384, sample at 41,943,040 + *d* + 16,384*i* for *i* from 0 through 511. The original offset is 16,384. Changing *d* leaves the certified trajectory and all five landing times fixed. It changes which prefixes contribute to the sum, including the final sample.

| Offset *d* | First sample in the 930-slot interval | Five rectangles | Six rectangles | Extra slots |
| ---: | --- | ---: | ---: | ---: |
| 1–3,279 | 47th | 507,810 | 507,779 | 31 |
| 3,280–4,290 | 47th | 507,841 | 507,810 | 31 |
| 4,291–5,697 | None | 507,841 | 507,841 | 0 |
| 5,698–8,322 | None | 507,873 | 507,873 | 0 |
| 8,323–13,504 | None | 507,905 | 507,905 | 0 |
| 13,505–16,384 | 46th | 507,967 | 507,936 | 31 |

The breakpoints are the five landing times modulo 16,384. [`demand_eq`](PilotFortyEight/Offsets.lean) shows that the full sequence of demands is constant within each row. At offset 4,290 the 47th sample is exactly the south landing and still needs only 930 slots. At offset 13,504 the 46th sample is exactly the north landing and still fits in 899 slots. These boundary cases determine which rows include a penalty.

## Why every optimum has to agree

The [finite search](PilotFortyEight/Options.lean) uses the [previous pilot's reduction](PilotForty/Menu.lean). Rounding any usable capacity down to the largest demand it meets leaves every numerical request covered. Removing duplicates then reduces the comparison to at most 64 subsets for each row and budget. The nested rectangles in the first table attain the resulting lower bounds.

At budgets one through five the same choice of capacities is optimal for every offset.

| Budget | Capacities used | Original total |
| ---: | --- | ---: |
| 1 | 1,056 | 540,672 |
| 2 | 961, 1,056 | 521,957 |
| 3 | 961, 1,024, 1,056 | 512,709 |
| 4 | 899, 961, 1,024, 1,056 | 509,919 |
| 5 | 899, 961, 992, 1,024, 1,056 | 507,967 |
| 6 | All requested levels | 507,936 |

The five-frame choice omits 930. Wherever a sample needs 930 slots it instead uses 961. [`forced_five`](PilotFortyEight.lean) proves the precise charge for every offset and sample index. At 42,696,704 this means paying for the southern strip before the walk first uses it.

For each of the five smaller budgets, [representative endpoints](PilotFortyEight/Footprints.lean) force all the available rectangles, even for samples with slack. With six choices some schedules leave one rectangle unused, but the least possible area at each endpoint forces the used rectangle directly. [`unique_footprints`](PilotFortyEight.lean) therefore identifies the exact cells covered by every optimum, for every budget from one to six and every offset.

## Reuse and remaining work

[The first continuation](PilotFortyEight/North.lean) reuses the previous complete checkpoint by definitional equality. Splitting five blocks at the crossings gives 517 pieces. Of these, 504 reference the preceding snapshot directly, eight start from separately generated boards agreeing on 6,634 nonempty tile occurrences, and five reuse 4,130 tile references under new keys. Lean verifies preservation of the decoded state through each enlargement.

[Liam Welsh's Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) gives the period-172 candidate with drift (2, −2). **The classification from blank remains open.** The theorem `AtlasFrontier.PilotFortyEight.prior_iff` reduces the remaining equality to reaching the proposed state at 100,384,768 in **50,053,120 more moves**, or 3,055 blocks. A [checked suffix](Bridge172/Suffix.lean) covers another 8,344 moves from that state to 100,393,112.

[ScheduleFortyEight](ScheduleFortyEight.lean) replaces only zero-based index 93 of [ScheduleForty](ScheduleForty.lean). It preserves all 866 records and windows, including the completed control at index 238. The [typed export](ScheduleFortyEightExport.lean) accounts for 181,406,010 proved prefix moves with 1,675,142,798,603 outstanding, including the 8,344 pending the join.

## Reproduce the checks

Run from `studies/atlas-cohort`. The first command checks the offset and capacity arguments independently of the long walks. The second regenerates the sources in memory and independently simulates the ant. The third adds the pilot proof and audit. The last command also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotFortyEight.Footprints
python3 -B verify_pilot_forty_eight.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_forty_eight.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_forty_eight.py
```

The [generator](generate_pilot_forty_eight.py) proposes 534 files with 8,197 intervals of at most 1,024 moves. Sharing within each stage supplies 6,867,752 references from 63,298 tile definitions. The [checker](verify_pilot_forty_eight.py) matches every generated file byte for byte, compares 8,210 complete tapes at 8,198 clocks and enumerates the 512 sample times for all 16,384 offsets. The 528 × 512 final frame has SHA-256 `4e27dee425bc712f5dd5c5d0cece7208a188574a20b5f88f7214f3223b283059` when encoded one byte per phase, x increasing fastest, starting at (−272, −272).

The default pilot audit builds 543 proof modules, checks dependencies of 8,808 theorems and runs the [typed prefix export](PilotFortyEightExport.lean). It repeats kernel replay on 28 modules including both pieces at each split. Use `--all-modules` to repeat kernel replay throughout the new pilot. The [schedule checker](verify_schedule_forty_eight.py) audits ten further theorems and compares the previous and new exports with the one-row change.

**Numerical forecast only.** Extending to 58,720,256 moves predicts just two exits, north at 51,253,540 and east at 56,975,451. The projected minimum over the original 512 endpoints is 559,251 slots, rising by 1,848 with only two rectangles. The ant ends at (38, 148), facing north and reading phase 7.
