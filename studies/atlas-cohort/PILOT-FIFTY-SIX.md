# Which rectangle should a two-frame plan omit?

[Proof from blank](PilotFiftySix.lean) · [Three-level theorem](PilotFiftySix/ThreeLevels.lean) · [Sample offsets](PilotFiftySix/Offsets.lean) · [Schedule](ScheduleFiftySix.lean) · [Verifier](verify_pilot_fifty_six.py)

Lean verifies **58,720,256 moves from blank** for `LLRRRLLLLLLRRLRL`. The ant faces north at (38, 148) and reads phase 7. The result includes the entire tape, with zeros outside [−272, 272) × [−272, 256). An independent replay counts 218,936 nonzero cells.

Both exits [predicted at the previous checkpoint](PILOT-FORTY-EIGHT.md) occur. Covering the 512 new block endpoints requires at least **559,251 tile slots**. With at most two rectangles the optimum is **561,099**. Every optimal pair incurs the extra **1,848 slots** by reserving the northern strip at each of the first 56 endpoints, before any departure needs it.

## What the walk requires

For a prefix of length *t*, a covering rectangle must include every departure from time 0 through *t* − 1. A first landing outside an edge changes the requirement strictly **after** that landing. Rectangles have boundaries on the 16-cell grid. A slot is the capacity for a 16 × 16 tile, and the cost is the sum of rectangle capacities at the sampled prefixes. The actual tape proofs use sparse tile maps. These geometric costs give no direct measure of storage or checking time.

| First landing | Added strip | Least dimensions in tiles | Slots | Original endpoints |
| --- | --- | ---: | ---: | ---: |
| Through 51,253,540 | Starting rectangle | 33 × 32 | 1,056 | 56 |
| 51,253,540 at (72, 240) | North | 33 × 33 | 1,089 | 349 |
| 56,975,451 at (256, −45) | East | 34 × 33 | 1,122 | 107 |

[The first stage](PilotFiftySix/North.lean) extends the exact previous tape through the northern exit. [The remaining stages](PilotFiftySix/Joined.lean) certify the eastern exit and characterize the necessary margins at every intermediate prefix. The [aligned rectangle test](PilotFiftySix.lean) allows the rectangle to shift or shrink, provided it covers the departures. With equal margins on all four sides of the starting rectangle, the original schedule requires 601,776 slots, an excess of 42,525.

## Two capacities for any three demands

The reusable theorem [`AtlasFrontier.ThreeLevels.optimal`](PilotFiftySix/ThreeLevels.lean) accepts an arbitrary finite list of sample indices, including repetitions. Each demand must belong to three levels *a* < *b* < *c*, and the maximum *c* must occur. A plan may offer up to two arbitrary natural-number capacities. Write *nₐ* and *nᵦ* for the frequencies of the first two levels.

**The minimum extra cost over serving each demand exactly is**

```text
min(nₐ × (b − a), nᵦ × (c − b)).
```

If all assigned capacities are at least *b*, each low request pays at least *b* − *a* extra. Otherwise one capacity lies below *b*, and the only other capacity has to meet *c*. Every middle request then pays at least *c* − *b* extra. Each bound is attainable by using its corresponding pair. Equality forces the cost at every sample. In a tie either assignment is optimal, and the theorem excludes any other optimal sequence of charges.

Here both gaps are 33 slots. Omitting 1,056 costs 56 × 33 = 1,848, whereas omitting 1,089 costs 349 × 33 = 11,517. The unique optimal pair of footprints therefore consists of the square and the final rectangle. The original schedule's last prepaid sample is 51,249,152, and the next sample at 51,265,536 already needs the square.

The [geometric argument](PilotFiftySix/Footprints.lean) uses one representative endpoint for each chosen capacity. Each representative needs the whole rectangle, so any optimum must cover the same cells even at endpoints where it has room to spare. [`unique_footprints`](PilotFiftySix.lean) applies with one, two or three rectangles at every sample offset.

## Changing the sample offset

For *d* from 1 through 16,384, take the 512 samples at 50,331,648 + *d* + 16,384 × *i*, where *i* runs from 0 through 511. The original schedule uses *d* = 16,384. Shifting the samples changes the last sampled time as well as the first.

| Offset *d* | Counts at 1,056 / 1,089 / 1,122 | One rectangle | Two rectangles | Three rectangles | Two-frame premium |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1–4,388 | 57 / 349 / 106 | 574,464 | 561,066 | 559,185 | 1,881 |
| 4,389–8,283 | 56 / 350 / 106 | 574,464 | 561,066 | 559,218 | 1,848 |
| 8,284–16,384 | 56 / 349 / 107 | 574,464 | 561,099 | 559,251 | 1,848 |

The two boundaries are the landing times modulo 16,384. [`demand_eq`](PilotFiftySix/Offsets.lean) reduces all possible offsets to the three rows above. At 4,388 the 57th sample is exactly the northern landing, so it still counts at 1,056. At 8,283 the 406th sample is exactly the eastern landing and still counts at 1,089. The [penalty proof](PilotFiftySix/Penalty.lean) and [`forced_two`](PilotFiftySix.lean) show that every offset incurs a premium. It is 1,881 for 4,388 offsets and 1,848 for the other 11,996.

## Evidence and remaining distance

The new [eight-stage proof](PilotFiftySix/Joined.lean) splits two blocks at the landings. Of 514 physical pieces, 504 use the preceding snapshot directly, eight start from separately generated boards agreeing on 7,466 nonempty tile occurrences, and two rekey 1,862 tile references when enlarging the frame. Lean checks preservation of the full decoded state.

**The period-172 classification from blank remains open.** [Liam Welsh's Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) proposes drift (2, −2). The theorem `AtlasFrontier.PilotFiftySix.prior_iff` leaves a gap of **41,664,512 moves**, or 2,543 blocks, to the required state at 100,384,768. An already [checked suffix](Bridge172/Suffix.lean) then covers 8,344 moves to 100,393,112.

[ScheduleFiftySix](ScheduleFiftySix.lean) changes only zero-based index 93 of [ScheduleFortyEight](ScheduleFortyEight.lean). It preserves all 866 record and window pairs and the completed control at index 238. The [typed export](ScheduleFiftySixExport.lean) has 189,794,618 proved prefix moves and 1,675,134,409,995 remaining, counting the suffix while its join is pending.

## Reproducing the checks

Run from `studies/atlas-cohort`. The first command checks just the general cost theorem. The second includes the geometric optimization without the long replay. The next two check the proposed boards and the new Lean pilot. The last command also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotFiftySix.ThreeLevels
LEAN_NUM_THREADS=2 lake build PilotFiftySix.Footprints
python3 -B verify_pilot_fifty_six.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_fifty_six.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_fifty_six.py
```

The [generator](generate_pilot_fifty_six.py) proposes 531 files and 8,210 intervals of at most 1,024 moves. Sharing within each stage supplies 7,702,216 tile references from 64,104 definitions. The [independent checker](verify_pilot_fifty_six.py) compares every generated file byte for byte, simulates 8,220 complete tapes at 8,211 clocks and checks all 16,384 schedules. The final 544 × 528 frame has SHA-256 `81bcd10875559bc534e4d5a355d317715ed049fb0712864db7ef08646832c676` using one byte per phase, x increasing fastest, from (−272, −272).

With 1,024-move intervals the [block ending at 54,427,648](PilotFiftySix/Block54427648.lean) took 1,265 seconds to build on an M5 Pro. Its neighboring blocks took about 23 seconds each. The generator now adds 16 intermediate checkpoints to this block alone, reducing its intervals to 512 moves. On a Ryzen 7 5700X the revised block built in 82 seconds and passed a separate kernel replay in 43 seconds. Different machines and background loads limit timing comparisons. The change leaves every other generated file byte-identical and preserves all sampled costs.

The default pilot audit builds 541 proof modules, checks dependencies of 8,807 theorems and runs the [typed prefix export](PilotFiftySixExport.lean). It repeats kernel replay for 24 modules, including both pieces at each exit and the block with shorter intervals. Use `--all-modules` to repeat kernel replay throughout the extension. The [schedule checker](verify_schedule_fifty_six.py) audits ten further theorems and checks the single replacement against both exports.

**Numerical forecast only.** Extending to 67,108,864 moves predicts exits south at 59,485,794, west at 62,894,485 and north at 63,229,020. Over the original 512 endpoints the projected minimum is 607,375 slots. Three rectangles add 735 slots. The ant ends at (152, −96), facing north and reading phase 10.
