# When does one cell explain every failed multiple?

Liam Welsh · 1 January 2027 · [Lean results](Ten.lean) · [Proof guide](TEN.md) · [Four priorities](PROGRESS.md)

On the blank walk for `LLRRRLLRLRLLLRR`, **ten rectangle tests that previously passed fail together for 78 consecutive starts**. One marked cell, (132, −49), explains them all. It also explains the failure of every larger multiple of the period, however large. Those larger lags have yet to pass even once.

This distinction matters. Earlier on the same walk, two previously successful tests fail at a shared cell. Of the many lags still waiting for a first success, lag 516 alone rules out that cell.

## Two kinds of failure

Positions start translating at 9,619,992. Incoming heading and the sequence of left and right turns follow [one step later](Ten.lean). From **T = 9,620,165**, readings and writes repeat every 172 moves with displacement (2, 2). The rectangle test passes at this base lag from T onwards. The longer tests below can fail while the observations keep repeating.

Use Tim McNamara’s [rectangle criterion](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25). For a positive multiplier *m*, compare the boards 172*m* moves apart, translating by (2*m*, 2*m*). On this translating tail the test examines the tight rectangle of departure sites and its forward copies. These rectangles include cells the ant never reads during the block. A **witness** is a cell of the earlier board whose symbol differs from its translated partner.

An **interruption** is a failure between successes at the same lag and drift. A failure before the first success is an **initial wait**. We consider failures only at these admissible multiples with their corresponding displacements. Other positive lags or displacements can never pass on this walk. All the intervals below are offsets from T, with the right endpoint excluded.

| Offsets | Interrupted multipliers | Common witnesses for the interruptions | Common witnesses for all failed multiples |
| --- | --- | --- | --- |
| [94, 172) | 2, 4 | (106, −81) | None |
| [266, 344) | 2–4 | None | None |
| [438, 516) | 2–4 | (106, −81) | (106, −81) |
| [610, 688) | 2–4 | (108, −79) | (108, −79) |
| [2,674, 2,752) | 5–14 | (132, −49) | (132, −49) |

At offsets 28–93 only multiplier 4 is interrupted. Its two witnesses both miss the failure of multiplier 3. At offsets 94–171, (106, −81) lies in copy 1 for multiplier 2 and in the original box for multiplier 4. It lies in no copy for multiplier 3. That lag, 516, first passes at offset 172. This is the **only interval with at least two interruptions where including the waits changes whether a shared cell exists**. In fact, [Lean proves](Ten/Waiting.lean) that at any start with an interruption from offset 172 onwards, every cell shared by the interruptions also explains every initial wait.

## The same three lags give three answers

Look at the three consecutive rows with multipliers 2–4. Each lasts 78 starts. In the first, lag 344 has just two unequal comparisons. The symbols along one line read 0 → 1 → 0, starting at (104, −83) and passing through (108, −79). For lag 516 the former cell faces another zero and the latter lies outside every copy. The first two lags alone already rule out a common witness.

One period later lag 344 has only one mismatch, 2 → 0 at (106, −81). Both other lags share it. One more period later its only mismatch is 1 → 0 at (108, −79). Again both other lags share it. The set of interrupted lags alone cannot tell us whether there is a common cell or identify it. [Exact comparisons](Ten/Changes.lean)

## Why the peak has one witness

Follow just lag 860. It has three interruptions, 860 starts apart. At offsets 954, 1,814 and 2,674 the same cell (132, −49) appears successively in copies 2, 1 and 0. The [complete list for this lag](Ten/Changes.lean) has just one other mismatch in each of the first two intervals. The comparison 0 → 1 at (122, −59) first lies in copy 1, then copy 0, then drops out. At the peak, the sole mismatch of lag 860 leaves only one possible shared cell.

At the peak, starts **9,622,839 through 9,622,916**, multipliers 1–4 pass, 5–14 are interrupted and all higher multipliers are still waiting. The earlier symbol at (132, −49) is 1. For every multiplier from 5 onwards the partner is east of all relevant marks and reads 0. The cell is in the original box throughout. So the only candidate works across all 780 interrupted tests and explains infinitely many other failures at the same starts.

The [schedule](ten-schedule.csv) has 25 interruptions on 14 multipliers. Its last row covers all multipliers ≥ 25. At 2,538 starts at least two lags are interrupted. Of these, 764 have no common witness, 780 have one and 994 have several. The figure of 780 **starts** is separate from the 78 × 10 **tests** at the peak. All positive multiples pass simultaneously exactly from 9,623,261 onwards.

## Including initial waits at every start

For all 3,096 starts from T until every multiple passes, [Lean gives six intervals](Ten/Failures.lean) with **no** single cell explaining every failed multiple.

| Offsets | Starts |
| --- | ---: |
| [0, 172) | 172 |
| [266, 344) | 78 |
| [688, 1,204) | 516 |
| [1,232, 1,298) | 66 |
| [1,404, 1,470) | 66 |
| [1,576, 1,642) | 66 |

That leaves **2,132 starts with a common witness** and **964 without**. Of the latter, 764 have overlapping interruptions with no shared cell, 144 lose their shared cell when waits are included, and 56 have initial waits alone. The last group is easy to check. At offsets 0–27 the witness sets for multipliers 3 and 5 are disjoint. At 688–715 multipliers 9 and 15 are disjoint. At the other 186 starts with initial waits alone, (134, −9) or (136, −7) works throughout the respective interval. From offset 3,096 no failed admissible multiple remains.

## Sources and scope

The [Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/7e28d9014666872bacf8088e2a4939e0854f5dce/rules/15/LLRRRLLRLRLLLRR.md) records the period, drift and first three clocks. It credits the [Langton’s Ant Project, volunteer rule 25,244](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25244&fields=1023), highway 1366, for this literal spelling. McNamara supplied the test and checker. Our [earlier numerical scan](SHARED.md#three-equal-windows) predicted the contrasting windows and the ten-way peak. Here we prove the schedule from blank, identify all common witnesses and distinguish interruptions from initial waits for this walk. Ten is its maximum. We make no claim of a maximum across rules.
