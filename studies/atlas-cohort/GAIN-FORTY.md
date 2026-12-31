# LLRRLLR through 42,074,112 moves and the first three western records

[Lean entry point](GainForty.lean) · [Guard proofs](GainForty/Guard.lean) · [Checker criterion](GainForty/Complete.lean) · [Previous checkpoint](GAIN-THIRTY-TWO.md)

**Lean verifies the blank run through 42,074,112 moves.** The proposed highway entrance at 80,669,075 remains open. The first westward exit from the previous frame makes the guard a genuine additional check. We can now describe exactly where the path enters the western region.

## Two frame exits

The [replay](GainForty/LLRRLLR.lean) adds 8,519,680 moves in 4,164 intervals. An outside landing is allowed. Only the following departure requires a larger frame.

| Completed moves | Position and heading | Event |
|---:|---|---|
| 41,914,193 | (−169, 42) west | First exit from 352 × 368, add a western tile column |
| 41,943,040 | (−70, −136) south | 85,333 nonzero phases after [28,847 guarded moves](GainForty/Guard.lean) |
| 42,069,243 | (184, −1) east | First exit from 368 × 368, add an eastern tile column |
| 42,074,112 | (60, 166) north | 86,855 nonzero phases after another 4,869 moves |

On the original tile grid [all 23 frame changes](GainForty/Growth.lean) are accounted for. The final prefix needs at least 6 extra tile columns on each side, 6 rows below, 5 above and 3 bits per cell. The resulting 384 × 368 frame covers every departure. The [final tape](GainForty/Endpoint.lean) fits a smaller rectangle, x = −170…184 and y = −183…170. Its minimum whole-tile size is 368 × 368.

## Three records answer every western quadrant query

For any prefix of *n* moves and any *a* ≤ −169, did a departure occur with x ≤ *a* and y ≥ *b*? [Lean proves](GainForty/Guard.lean) that the answer is yes exactly when one of these rows has time less than *n*, x ≤ *a* and y ≥ *b*.

| Time | x | y |
|---:|---:|---:|
| 41,914,193 | −169 | 42 |
| 42,023,453 | −169 | 44 |
| 42,054,927 | −170 | 43 |

The first row is redundant at the final time alone. It is indispensable if the answer must be correct **at every prefix**. The [general theorem](GainForty/Records.lean) proves that every exact list of such timed points must contain all three records, even if artificial points are allowed.

Before the first exit, frame bounds exclude the entire region. The checker then tests all 159,919 departures directly. [Three guard thresholds](GainForty/Stages.lean) give the least relaxation needed at each time, independently of the frame and bit requirements. In particular, x ≤ −169 and y ≥ 45 remains untouched throughout. This includes the western sample and every cell that the [approach test](GAIN-TWENTY-FOUR.md) requires to stay blank. A tape containing zeros alone would not prove this, since phases can wrap.

## Moving the one-tile test

[For any word and guard](GainForty/Complete.lean), guarded replay succeeds exactly when the departures fit the frame, the writes fit the bit budget and each departure passes the guard. Removing a satisfied guard preserves the exact sparse result.

For LLRRLLR the [90-bit mask](GAIN-THIRTY-TWO.md) now works in **any three-bit layout** putting all 37 probes in one tile. [One shift](GainForty/Relocate.lean) aligns the tile to (−175, 90). The stricter 111-bit reading works the same way. No whole-tile padding of the present replay grid can achieve this alignment.

[Of 210 minimum tiled origins](GainForty/Placements.lean) for the saved state, 54 support a single lookup. Exactly 48 can grow to a 400 × 400 single-lookup frame covering the numerically predicted approach rectangle, x = −189…201 and y = −197…189. Each adds one tile on every side. All [56 layouts](GainThirtyTwo/Alignment.lean) that meet the latter rectangle and lookup conditions, including those without such a compact predecessor, would accept the verified prefix and encode its endpoint. This does not establish that the future path fits any of them.

## What remains

Each route below would imply the four predicted onsets at 80,669,024, 80,669,025, 80,669,075 and 80,669,123.

| Further moves | Destination | Required evidence |
|---:|---:|---|
| 38,594,816 | 80,668,928 | Equality to the [supplied full tape](GAIN-ONLY.md) |
| 38,594,901 | 80,669,013 | Guarded departures, pose and partial test |
| 38,594,963 | 80,669,075 | Terminal frame, six masks and [one extra phase](GAIN-SIXTEEN.md) |

For a sufficient single-tile layout, [`terminal_exact`](GainForty.lean) makes the second route equivalent to acceptance by the relocated checker. Its extra condition is precisely that the remaining departures fit the chosen frame. A natural next checkpoint is 50,331,648. The next predicted exit on the existing grid is north at 53,490,032.

## Reproduction

From this directory, the general criteria can be built separately. The [full audit](verify_gain_forty.py) regenerates the certificates, builds the proof, checks axioms and compares full tapes against independent C++ replay.

```sh
lake build GainForty.Records GainForty.Complete
python3 -B verify_gain_forty.py --forecast
```

The 11 prefix checkpoints and 13 optional later predictions also agree with Golly 5.0 endpoint states. Six new Golly endpoints were continued from the earlier west-exit run and cross-checked against Swift from blank. These comparisons cover poses and complete tapes. The departure history is verified separately in Lean. Options include `--atlas PATH` for the pinned CSV, `--golly DIR` for `DIR/run-<clock>/state.json` files and `--fresh` for a full kernel replay including dependencies.
