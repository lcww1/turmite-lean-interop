# Which two rectangles save the most?

[Proof from blank](PilotSeventyTwo.lean) · [General two-capacity theorem](PilotSeventyTwo/TwoCapacities.lean) · [Sample offsets](PilotSeventyTwo/Offsets.lean) · [Schedule](ScheduleSeventyTwo.lean) · [Verifier](verify_pilot_seventy_two.py)

Lean verifies **75,497,472 moves from blank** for `LLRRRLLLLLLRRLRL`. The ant faces north at (−196, −86) and reads phase 3. The proof specifies the complete tape, including zeros outside [−304, 288) × [−288, 288). An independent replay counts 259,134 nonzero cells.

The three [predicted exits](PILOT-SIXTY-FOUR.md) occur in order, east, north and west. The minimum cost across the 512 new block endpoints is **637,721 tile slots**. Four rectangles attain this bound. Reducing the budget to three costs **2,124** extra slots because the northern strip must be reserved early at 59 samples.

With just two rectangles the optimal pair consists of the starting square and the final rectangle. It saves **36,487** slots over using the final rectangle throughout. A general theorem explains how to find the optimal pair by testing one number per demand level.

## What the walk requires

A prefix of length *t* has departures at times 0 through *t* − 1. A landing outside the old rectangle therefore changes the coverage requirement strictly **after** the landing time. Rectangle edges lie on the 16-cell grid. A slot holds one 16 × 16 tile. Our cost is the sum of rectangle capacities at the sampled prefixes. The actual proofs use sparse tile maps, so these geometric costs do not measure storage or verification time.

| Prefix length *t* | First landing outside the previous rectangle | Dimensions in tiles | Slots | Endpoints |
| --- | --- | ---: | ---: | ---: |
| 67,108,864–72,700,147 | Starting square | 35 × 35 | 1,225 | 341 |
| 72,700,148–73,676,440 | East at (272, −29) | 36 × 35 | 1,260 | 59 |
| 73,676,441–75,281,045 | North at (−88, 272) | 36 × 36 | 1,296 | 98 |
| 75,281,046–75,497,472 | West at (−289, 80) | 37 × 36 | 1,332 | 14 |

[Eight stages](PilotSeventyTwo/Joined.lean) extend the previous complete checkpoint. The [aligned rectangle test](PilotSeventyTwo.lean) allows shifting and shrinking so long as every chosen rectangle covers the whole preceding history of departures. Requiring equal growth on all four sides of the initial square raises the minimum to 651,824 slots, an excess of 14,103.

## A direct test for two capacities

The reusable theorem [`AtlasFrontier.TwoCapacities.optimal`](PilotSeventyTwo/TwoCapacities.lean) takes a finite list of samples and natural-number demands. The list can repeat indices. Write *P* for the largest demand, which must occur. A plan can use up to two arbitrary capacities, and each assigned capacity must cover its demand.

For each demand level *x*, compute

> (number of samples whose demand is at most *x*) × (*P* − *x*).

**The largest product is the maximum saving over charging the peak everywhere.** To attain it, choose a maximizing *x*, charge *x* at all the samples it can serve and charge *P* elsewhere. Every optimal assignment has this form. Ties are allowed.

One capacity must cover *P*. If another capacity below *P* is ever used, round it down to the largest demand level it can serve. Assigning this level wherever it suffices and *P* otherwise cannot increase any charge. If all charges were already at least *P*, take *x* = *P*. This reduces the problem to one threshold. Summing the pointwise savings gives the product above. Equality in the sum forces equality at every sample.

| Lower capacity | Samples covered | Saving per use | Total saving |
| ---: | ---: | ---: | ---: |
| 1,225 | 341 | 107 | 36,487 |
| 1,260 | 400 | 72 | 28,800 |
| 1,296 | 498 | 36 | 17,928 |
| 1,332 | 512 | 0 | 0 |

The winning pair therefore costs 681,984 − 36,487 = **645,497**. With three rectangles, the earlier [one-omission theorem](PilotSixtyFour/OneOmission.lean) gives a different test. Omitting 1,225 costs 341 × 35 = 11,935, omitting 1,260 costs 59 × 36 = 2,124, and omitting 1,296 costs 98 × 36 = 3,528. Hence every optimum omits 1,260 and uses the 36 × 36 square early at the 342nd through 400th samples, from 72,712,192 to 73,662,464.

The [geometric proof](PilotSeventyTwo/Footprints.lean) identifies a sample that needs the whole rectangle at each chosen capacity. These samples exhaust the budget. Thus [`unique_footprints`](PilotSeventyTwo.lean) fixes the cells covered at every endpoint, including those with spare capacity. This holds for each budget from one through four and at every offset below.

## Shifting the samples

Take 512 samples at 67,108,864 + *d* + 16,384 × *i*, where *i* runs from 0 through 511. Moving *d* changes both the first and the last sampled prefix. The original block endpoints use *d* = 16,384.

| Offset *d* | Counts at 1,225 / 1,260 / 1,296 / 1,332 | One rectangle | Two | Three | Four | Saving from the fourth |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1–4,339 | 342 / 59 / 98 / 13 | 681,984 | 645,390 | 639,738 | 637,614 | 2,124 |
| 4,340–12,949 | 341 / 60 / 98 / 13 | 681,984 | 645,497 | 639,809 | 637,649 | 2,160 |
| 12,950–13,976 | 341 / 60 / 97 / 14 | 681,984 | 645,497 | 639,845 | 637,685 | 2,160 |
| 13,977–16,384 | 341 / 59 / 98 / 14 | 681,984 | 645,497 | 639,845 | 637,721 | 2,124 |

The landing times modulo 16,384 give the three cuts, in the order east, west, north. [`demand_eq`](PilotSeventyTwo/Offsets.lean) reduces all possible offsets to these four rows. The [optimal capacities](PilotSeventyTwo/Options.lean) stay the same throughout. The saving from the fourth rectangle depends only on the number of samples between the eastern and northern exits. The western cut leaves it unchanged. [`forced_three`](PilotSeventyTwo.lean) identifies the samples paying an extra 36 slots. The [offset count](PilotSeventyTwo/Penalty.lean) gives 2,124 extra slots for 6,747 offsets and 2,160 for the other 9,637.

## Evidence and remaining distance

The replay splits three blocks at the landings. Of 515 pieces, 504 use the previous snapshot directly. Eight start from separately generated boards agreeing on 8,640 nonempty tile occurrences. Three rekey 3,330 tile references as the frame grows. Lean checks preservation of the complete decoded state.

**The period-172 classification from blank remains open.** [Liam Welsh’s Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean) proposes drift (2, −2). The theorem `AtlasFrontier.PilotSeventyTwo.prior_iff` leaves **24,887,296 moves**, or 1,519 blocks, to the required tape and pose at 100,384,768. The already [checked suffix](Bridge172/Suffix.lean) then covers 8,344 moves to 100,393,112.

[ScheduleSeventyTwo](ScheduleSeventyTwo.lean) changes only zero-based index 93 of [ScheduleSixtyFour](ScheduleSixtyFour.lean). It preserves all 866 record and window pairs and the completed control at index 238. The [typed export](ScheduleSeventyTwoExport.lean) totals 206,571,834 proved prefix moves and 1,675,117,632,779 remaining, counting the suffix while its join is pending.

## Reproducing the checks

Run from `studies/atlas-cohort`. The first command checks the general two-capacity theorem. The second adds geometry and offset calculations without the long replay. The next two check the generated boards and the Lean pilot. The schedule check also imports the much larger [completed control](MEGA100.md).

```sh
LEAN_NUM_THREADS=2 lake build PilotSeventyTwo.TwoCapacities
LEAN_NUM_THREADS=2 lake build PilotSeventyTwo.Footprints
python3 -B verify_pilot_seventy_two.py --replay-only --forecast
LEAN_NUM_THREADS=2 python3 -B verify_pilot_seventy_two.py
LEAN_NUM_THREADS=2 python3 -B verify_schedule_seventy_two.py
```

The [generator](generate_pilot_seventy_two.py) proposes 532 modules with 8,195 intervals of at most 1,024 moves. Sharing within stages supplies 8,909,882 tile references from 65,053 definitions. The [independent checker](verify_pilot_seventy_two.py) compares every generated module byte for byte, simulates 8,206 complete tapes at 8,196 clocks and checks all 16,384 offsets. The final 592 × 576 frame has SHA-256 `8ecd29a59fc016134aac163aa113e02783172b0afdd23f5faf58de23d51e2376` using one byte per phase, x increasing fastest, from (−304, −288).

The default pilot audit builds 542 proof modules, checks the dependencies of 8,810 theorems and runs the [typed prefix export](PilotSeventyTwoExport.lean). It repeats kernel replay for 25 modules, including both pieces at each landing. Use `--all-modules` to repeat kernel replay for all 542. The [schedule checker](verify_schedule_seventy_two.py) audits ten more theorems and checks the replacement against both exports.

**Numerical forecast only.** Extending to 83,886,080 moves predicts exits south at 78,941,650 and north at 82,010,472. The next 512 block endpoints have a projected minimum of 697,413 slots. Using two rectangles would add 6,919. The ant ends at (144, −184), facing south and reading phase 7, with 275,948 nonzero cells.
