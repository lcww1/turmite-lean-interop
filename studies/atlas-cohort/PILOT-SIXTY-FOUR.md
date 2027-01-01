# What does the fourth rectangle save?

[Proof from blank](PilotSixtyFour.lean) · [General cost theorem](PilotSixtyFour/OneOmission.lean) · [Sample offsets](PilotSixtyFour/Offsets.lean) · [Schedule](ScheduleSixtyFour.lean) · [Verifier](verify_pilot_sixty_four.py)

Lean verifies **67,108,864 moves from blank** for `LLRRRLLLLLLRRLRL`. The ant faces north at (152, −96) and reads phase 10. The proof specifies the complete tape, including zeros outside [−288, 272) × [−288, 272). An independent replay counts 234,634 nonzero cells.

All three exits [predicted at the previous checkpoint](PILOT-FIFTY-SIX.md) occur. Four rectangles suffice to cover the growing history at the 512 new block endpoints for **607,375 tile slots**. Three rectangles cost at least **608,110**. Every optimal three-rectangle plan reserves the northern strip before the ant reaches it. The fourth rectangle saves 35 slots at each of 21 endpoints, for a total of **735 slots**.

## What each prefix needs

A prefix of length *t* has departures at times 0 through *t* − 1. The first landing outside a rectangle therefore changes the coverage requirement strictly **after** the landing time. The table gives the least rectangles whose edges lie on the 16-cell grid. A tile slot covers 16 × 16 cells. We sum the rectangle capacities at the sampled times. The actual proofs use sparse maps, so the geometric cost alone does not determine their storage requirements or checking time.

| Prefix length *t* | First landing outside the previous rectangle | Dimensions in tiles | Slots | Endpoints |
| --- | --- | ---: | ---: | ---: |
| 58,720,256–59,485,794 | Starting rectangle | 34 × 33 | 1,122 | 46 |
| 59,485,795–62,894,485 | South at (71, −273) | 34 × 34 | 1,156 | 208 |
| 62,894,486–63,229,020 | West at (−273, 60) | 35 × 34 | 1,190 | 21 |
| 63,229,021–67,108,864 | North at (−114, 256) | 35 × 35 | 1,225 | 237 |

The [first stage](PilotSixtyFour/South.lean) extends the previous tape through the southern landing. The [remaining stages](PilotSixtyFour/Joined.lean) certify the west and north landings and give exact margin requirements at every intermediate prefix. The [aligned rectangle test](PilotSixtyFour.lean) permits shifting and shrinking as long as each rectangle covers all preceding departures. Growing the starting rectangle by equal margins on all four sides costs at least 638,772 slots, an excess of 31,397.

## Omitting one capacity

The reusable theorem [`AtlasFrontier.OneOmission.optimal`](PilotSixtyFour/OneOmission.lean) extends the earlier [three-level result](PilotFiftySix/ThreeLevels.lean). Let the demands at finitely many samples belong to a set of *n* distinct natural numbers, with *n* ≥ 2. Sample indices can repeat. The largest demand must occur. A plan may use up to *n* − 1 arbitrary capacities, each covering its assigned demand. For every level *x* below the maximum, compute

> frequency of *x* × (next larger level − *x*).

**The smallest product is the minimum extra cost.** Every optimal assignment can be obtained by choosing a minimizing level and raising all its occurrences to its successor. All other demands stay unchanged. Any minimizer works, including ties.

To see why, round each used capacity down to the largest demand level it can serve. At least one level is missing from the rounded list. The observed maximum must be present. Every sample at a missing level therefore costs at least its successor. Raising just that missing level achieves the bound for its product. At equality there can be no further excess at any sample.

Here dropping 1,122 costs 46 × 34 = 1,564 slots. Dropping 1,156 costs 208 × 34 = 7,072. Dropping 1,190 costs only 21 × 35 = 735. The [unique optimum](PilotSixtyFour/Options.lean) therefore skips the 35 × 34 rectangle. The 255th through 275th samples, at 62,898,176 through 63,225,856, must use the 35 × 35 square early.

The [geometric proof](PilotSixtyFour/Footprints.lean) picks a representative sample for each chosen capacity that needs the entire rectangle. These representatives exhaust the budget. Thus [`unique_footprints`](PilotSixtyFour.lean) fixes the covered cells at every sample, including those where the rectangle has space to spare. This holds for budgets of one through four rectangles and every offset below.

## Moving the samples

For each *d* from 1 through 16,384, take samples at 58,720,256 + *d* + 16,384 × *i*, for *i* from 0 to 511. Changing *d* moves both the first sample and the last one. The original block endpoints use *d* = 16,384.

| Offset *d* | Counts at 1,122 / 1,156 / 1,190 / 1,225 | One rectangle | Two | Three | Four | Saving from the fourth |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1–3,164 | 47 / 208 / 21 / 236 | 627,200 | 609,605 | 608,007 | 607,272 | 735 |
| 3,165–11,874 | 47 / 208 / 20 / 237 | 627,200 | 609,605 | 608,007 | 607,307 | 700 |
| 11,875–12,693 | 46 / 209 / 20 / 237 | 627,200 | 609,605 | 608,041 | 607,341 | 700 |
| 12,694–16,384 | 46 / 208 / 21 / 237 | 627,200 | 609,674 | 608,110 | 607,375 | 735 |

The three cuts are the landing times modulo 16,384, in the order north, south, west. [`demand_eq`](PilotSixtyFour/Offsets.lean) reduces all offsets to these four rows. The unique least expensive omission stays at 1,190. The frequency of this demand changes only at the northern and western cuts. [`forced_three`](PilotSixtyFour.lean) identifies the samples carrying the extra 35 slots in every optimum. The [offset count](PilotSixtyFour/Penalty.lean) gives 735 extra slots for 6,855 offsets and 700 for the other 9,529.

## Proof scope and outstanding gap

The eight stages split three blocks at the landings. Of 515 pieces, 504 use the previous snapshot directly. Eight join separate stages that agree on 8,008 nonempty tile occurrences. Three rekey 2,988 tile references as the frame changes. Lean verifies preservation of the complete decoded state.

**The period-172 classification from blank remains open.** [Liam Welsh’s Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) proposes drift (2, −2). The theorem `AtlasFrontier.PilotSixtyFour.prior_iff` leaves **33,275,904 moves**, or 2,031 blocks, to the required tape and pose at 100,384,768. The already [checked suffix](Bridge172/Suffix.lean) then covers 8,344 moves to 100,393,112.

[ScheduleSixtyFour](ScheduleSixtyFour.lean) changes only zero-based index 93 of [ScheduleFiftySix](ScheduleFiftySix.lean). It preserves all 866 record and window pairs and the completed control at index 238. The [typed export](ScheduleSixtyFourExport.lean) totals 198,183,226 proved prefix moves and 1,675,126,021,387 remaining, counting the suffix while its join is pending.

## Reproducing the checks

Run from `studies/atlas-cohort`. The first command checks the general cost theorem. The second adds the geometry and offset calculations without the long replay. The next two check the generated boards and the Lean pilot. The schedule check also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotSixtyFour.OneOmission
LEAN_NUM_THREADS=2 lake build PilotSixtyFour.Footprints
python3 -B verify_pilot_sixty_four.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_sixty_four.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_sixty_four.py
```

The [generator](generate_pilot_sixty_four.py) proposes 532 modules with 8,195 intervals of at most 1,024 moves. Sharing within stages supplies 8,247,737 tile references from 64,369 definitions. The [independent checker](verify_pilot_sixty_four.py) compares every generated module byte for byte, simulates 8,206 complete tapes at 8,196 clocks and checks all 16,384 offsets. The final 560 × 560 board has SHA-256 `d72590f4ebfe12e6cb0a45387ddf1d9e759f470cc43fde1e9e9add495e38c31c` using one byte per phase, x increasing fastest, from (−288, −288).

The default pilot audit builds 542 proof modules, checks the dependencies of 8,806 theorems and runs the [typed prefix export](PilotSixtyFourExport.lean). It repeats kernel replay for 25 modules, including both pieces at each landing. Use `--all-modules` to repeat kernel replay for all 542. The [schedule checker](verify_schedule_sixty_four.py) audits ten more theorems and checks the replacement against both exports.

**Numerical forecast only.** Extending to 75,497,472 moves predicts exits east at 72,700,147, north at 73,676,440 and west at 75,281,045. The original 512-endpoint sampling projects a minimum of 637,721 slots. Three rectangles would add 2,124. The ant ends at (−196, −86), facing north and reading phase 3, with 259,134 nonzero cells.
