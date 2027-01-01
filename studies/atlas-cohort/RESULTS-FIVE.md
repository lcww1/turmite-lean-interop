# Five interruptions, one cell

Liam Welsh · 1 January 2027 · [Lean theorem](Five.lean) · [Proof guide and verification](FIVE.md) · [Progress](PROGRESS.md)

The blank-grid walk for `LRLRRLRRLRRLRLL` repeats its readings every 610 moves with drift (−7, −5) from move 905,365. A rectangle covering those moves can include cells the ant skips. At **every start from 908,381 to 908,412**, five previously successful rectangle tests fail together. The same old mark defeats them all.

Use Tim McNamara’s rectangle condition. On the translating tail, compare the two boards one lag apart over the smallest rectangle containing the departures and all its forward translates. Each symbol must agree with the symbol one displacement ahead on the later board.

Fix a lag and displacement. Call a failure an *interruption* if this very test passes both earlier and later. At the peak, the first two multiples of 610 pass. The next five are interrupted. Every higher multiple still awaits its first pass. A count of all failed tests would be infinite.

| Multiplier | Lag | Disagreements per start in the first copy, in three successive stretches |
| ---: | ---: | ---: |
| 3 | 1,830 | 2 / 2 / 1 |
| 4 | 2,440 | 26 / 21 / 15 |
| 5 | 3,050 | 39 / 29 / 18 |
| 6 | 3,660 | 49 / 34 / 18 |
| 7 | 4,270 | 52 / 35 / 18 |

The stretches last 20, 2 and 10 starts. In each, the eastern edge is fixed at −70, −71 or −72 respectively. The cell **(−72, 59)** holds 1 and faces 0 in every test. In the last ten starts it is the only disagreement at lag 1,830. This proves uniqueness across all 160 tests, even though most tests have several witnesses.

The corners alone give a misleading picture. At lag 4,270 **all four corners agree with their translates in every copy**. At lag 3,660, for the first 20 starts, the southeast corner and the cell immediately north both show 4 → 1 → 0. In the second copy they contribute two more disagreements at (−112, 14) and (−112, 15). No later copy adds one. Counting by start, lag, copy and cell gives **4,302 + 40 = 4,342**. [Download the 160 comparisons](peaks-five.csv).

## Why five is the maximum

Lean classifies every start, lag and displacement for this walk. Only eight multipliers have interruptions. Their 17 intervals cover 5,508 starts, with exactly 32 starts at the maximum. Every positive multiple passes with its corresponding drift from move 912,785 onwards. The [proof](Five/Schedule.lean) uses the earlier blank certificate. A separate [history proof](Five/Paint.lean) dates the only departure from the shared cell to 670,879, immediately after the only departure from (−71, 59).

## Does every overlap work this way?

In the [numerical survey](SHARED.md), 45 words have simultaneous interruptions. At every recorded maximum start for each of those words, at least one cell witnesses all the interruptions at that start. Only 28 words have a witness that works across **all** their maximum starts. Away from those maxima, 7,824 overlapping starts have no shared cell. The survey is a finite comparison. The all-lag theorem here is for one word.

The [Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/7e28d9014666872bacf8088e2a4939e0854f5dce/rules/15/LRLRRLRRLRRLRLL.md) credits volunteer rule 26,917 for the reflected geometry. The [earlier scan](REVIEW-SWITCH56.md) already predicted the five-way overlap. The contribution here is the proof from blank, its exact scope and the explanation in terms of individual cells. See [sources and attribution](../../NOTICE.md).

The same round adds [17 short paths](SHORT2000.md), completes [LLRRLLR from blank](GAIN-FINISH.md) and extends the [period-172 prefix](PILOT-FORTY.md) to 41,943,040 moves.
