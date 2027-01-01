# One highway switches corners

[Lean proof from blank](SwitchJoin.lean) · [Proof guide](SWITCH56.md) · [Evidence and credit](REVIEW-SWITCH56.md) · [All four priorities](PROGRESS.md)

A rectangle can match the next stretch of an ant’s highway, fail a few starts later and then work again. For the primitive rule `LLLRLLRRLLLLRRR`, **no single choice of northeast or southwest corner explains all the interruptions**. At two different lags, the southwest corner interrupts both tests at the same 84 starts. The marks involved are always two cells apart.

Start the ant on a blank square grid, at the origin facing north. The positions repeat up to translation from move **62,357,191**. One move later the heading, turn and symbol under the ant repeat as well. Every 124 moves the ant advances two cells east and two south. Lean now proves the entrance from blank. This closes the hypothesis of the [earlier two-sided calculation](OPPOSITE.md#the-conditional-switch).

## Which starts work?

Use Tim McNamara’s translated rectangle test. Enclose one lag’s departures in a box. Its initial symbols must recur on the successive translated boxes. One disagreeing corner of the smallest box also obstructs every enlargement. The ant can keep translating even while some of those cells disagree.

Write **offset 0** for start 62,357,192. Each row gives every successful start at that lag. Bounds in this table are inclusive. The displacement must be the corresponding multiple of (2, −2). No other positive lag or displacement works.

| Lag in moves | Successful offsets | Interrupted offsets | Marked corner |
| ---: | --- | --- | --- |
| 124 | 0–7 and 122 onward | 8–121 | Northeast |
| 248 or 372 | 122 onward | None | |
| 496 | 122–272 and 357 onward | 273–356 | Southwest |
| 620 | 122–148 and 357 onward | 149–356 | Southwest |
| Every multiple of 124 from 744 up | 357 onward | None | |

An **interruption** requires a success before the failure and a success after it, at the same lag and drift. Initial waits are excluded. This gives 114 + 84 + 208 = **406 interrupted pairs of start and lag**, spread over **322 distinct starts**. Only offsets 8–121 on the translating tail fail at every lag. Every positive multiple passes from offset 357.

## Two marks at once

The 84 interrupted starts at lag 496 all lie inside the interruption at lag 620. Both tests compare a nonzero symbol with zero. The two cells have the same horizontal coordinate, and the longer test always reaches two rows farther south.

| Offsets | Southwest at 496 | Symbol | Southwest at 620 | Symbol |
| --- | --- | ---: | --- | ---: |
| 273–338 | (541, 286) | 3 | (541, 284) | 4 |
| 339–354 | (541, 285) | 7 | (541, 283) | 4 |
| 355–356 | (542, 285) | 3 | (542, 283) | 1 |

At the shorter lag of 124, the northeast mark changes from (542, 302) to (543, 302) at offset 38. Each of these cells is visited exactly twice over the infinite walk, both times before offset zero. Other cells can also disagree. The corner is a sufficient witness.

## What happened before the highway?

At **58,720,256**, the requested checkpoint, there are 32 extreme sites among all positions reached so far. This is a different use of corners. One site is extreme to the northwest when no other reached site is both as far west and as far north.

The extra site (−309, 602) first appears at 57,355,281 and loses its place at 58,732,216. The ant departs from (−310, 601) and lands just west of the old extreme. From the state immediately before that loss, **77 moves give 14 single losses, one double loss and 62 moves without a frontier change**. The [two-row lemma](../../docs/CornerRow.md) explains the last double loss.

Four translated traces agree on eight successive positions, headings and readings. The seventh position removes one extreme in the first three traces and two in the last. Even this much local agreement leaves a question about the earlier visited set. This finite comparison makes no claim that a highway starts there.

The [Atlas record](https://github.com/lcww1/turmite-highway-atlas/blob/15f7d81f283ca891c1e75425e85c9b7016f65b80/rules/15/LLLRLLRRLLLLRRR.md) already reports the period, drift and the first three onset times. It credits the volunteer Langton’s Ant Project with an earlier equivalent traversal. The contribution here is the blank Lean proof, the classification of overlapping interruptions and the earlier frontier calculation.
