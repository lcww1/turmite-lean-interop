# Twice around a square

[Corner lifetime](SWITCH16.md) · [Library theorem](../../docs/ExtremeVisits.md) · [264 paths](Sample264.lean) · [One tile](GAIN-THIRTY-TWO.md) · [Bridge checks](BRIDGE-COST.md) · [Scope and credit](REVIEW-SWITCH16.md) · [Ledger](PROGRESS.md)

The ant following `LLLRLLRRLLLLRRR` runs twice around a unit square. At the lower-right site it reads 0 and then 1, leaving a 2. Nearly half a million moves later the site remains a southeast extreme of its path. **How much does the 2 tell us?**

Usually very little. This word has 15 letters, so the same digit could stand for 17 departures, or 32. At an extreme, two outward neighbours remain unvisited. The incoming and outgoing edges of every completed visit must use the other two neighbours. Since the incoming axis at a given site is fixed, this forces the same turn on each visit. The [proof](../../docs/ExtremeVisits.md) handles the starting cell separately. This word begins LLLR, so a fourth departure would turn the opposite way. The [general theorem](../../TurmiteInterop/ExtremeVisits.lean) gives an exact count at every extreme, for any cyclic word using both turns, from blank.

At **16,777,216 moves** the four boundaries have 22 distinct extremes. Lean proves that 21 have three departures and just one has two. That site, (376, 341), is a southeast extreme from 16,329,027 through 17,276,018 inclusive. The next landing is ten cells below it. The ant returns to the site itself 84 moves later. The landing below it has already ended its time as an extreme.

What happens to the other 21? [Lean verifies each first loss](Sweep22.lean). Each of the 21 stays extreme until the ant returns and steps off it for the fourth time. The exception is twentieth in the loss order. The ant steps off (375, 332) at 17,276,017, removing that neighbour from the southeast list at 17,276,018. One move later it removes (376, 341) from a distance. By **17,276,158** none of the original 22 is still extreme in its original direction.

Does every three-departure extreme last until the next visit? The same rule supplies a counterexample by move 26. The ant has already stepped off (0, 1) three times when a landing at (−1, 1) removes it from the northwest list. [The first seven cyclic letters](../../docs/TurnPrefix.md) determine that entire opening.

## A second square, with a condition

Translate the earlier square by (167, −39). The result is the square in the proposed approach to the [corner switch](SWITCH-GUARD.md) at move 62,357,192. The two passages share **28 consecutive positions** after translation. The interval of matching positions, headings and symbols around the two circuits lasts **14 moves**. The next symbols are 4 and 5. Both mean left, so the positions keep matching.

The earlier trace is proved from blank. The [comparison](Switch16/Twins.lean) assumes the approach condition for the later trace. A finite resemblance cannot discharge it. From the verified state at the loss of (376, 341) we still need **44,311,437 moves** to the proposed cut. Under the condition the moving rectangle’s northeast corner causes an interruption at lag 124 and its southwest corner causes interruptions at lags 496 and 620. These are corners of a rectangle moving with the ant. The earlier southeast extreme is a property of the whole path up to an instant.

## Three other checks

* **How long can the clocks separate?** The [26 new short paths](SHORT350.md) include a primitive example with period 110. Readings begin translating 114 moves after positions, then Tim McNamara’s rectangle test takes eight more. On a [separate period-328 path](GAP328.md), only lag 328 works for the first 50 passing starts. No lag works for the next 272 starts. From 509,045 every positive multiple of 328 works. At 509,413, one period after recovery, the ant finally leaves behind all sites it visited through move 508,729.
* **How much of the tape matters?** For `LLRRLLR`, [37 sites fit in one tile](GAIN-THIRTY-TWO.md). Under the pose, guard and valid-phase assumptions, 90 individual bit tests suffice and each is necessary. The proof from blank reaches 33,554,432 moves. It has yet to reach the proposed test.
* **What can be checked independently?** For the [completed control](MEGA100.md) three workers replayed 282 previously compiled modules covering 4,587,520 moves. A separate [period-172 result](BRIDGE-COST.md) locates the first clear cut at 100,393,710 conditional on the proposed checkpoint at 100,384,768.

The [project ledger](PROGRESS.md) counts 3,460 blank classifications among 4,880 spellings. Neither partial trajectories nor seeded examples increase that count.
