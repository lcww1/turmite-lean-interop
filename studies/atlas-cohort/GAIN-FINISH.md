# LLRRLLR from blank

[Lean entry point](GainFinish.lean) · [Earlier checkpoint](GAIN-SEVENTY-TWO.md) · [Terminal certificate](GAIN-ONLY.md) · [Verification](#verification)

**The blank orbit reaches the proposed entrance.** Its least positive positional lag is 204 and its displacement is (−2, 2). The four starts below are exact for every lag 204*m* paired with drift (−2*m*, 2*m*) for a positive integer *m*. No other positive lag and drift pair works. Times count moves from the blank board, before the next read and write.

| Earliest start | What agrees from then on |
|---:|---|
| 80,669,024 | Position |
| 80,669,025 | Position and incoming heading. Relative turns also repeat from here. |
| 80,669,075 | Full observations, including the phase read |
| 80,669,123 | Tim McNamara’s translated-cycler rectangle conditions |

`GainFinish.clocks` gives all four equivalences. The [rectangle proof](GainFinish/Spectrum.lean) uses the [seeded result](GainTwentyFour/Rectangles.lean) to show that **every** admissible multiple works from the same threshold. The first 48 observation starts fail the rectangle test. At the wrap, sliding the tight 204-departure box from start 80,669,074 to 80,669,075 raises its north edge from 96 to 97. The dropped site (−169, 95) stays inside and the added site (−171, 97) accounts for the gain. One period later the north edge rises from 98 to 99. See `GainFinish.north_gain` and the [two-site argument](GainOnly/Boundary.lean).

## How the gap closes

The [previous proof](GainSeventyTwo.lean) ends at 75,497,472. Another 5,171,541 moves take the head to (−169, 100) facing west. The first exit from the previous 400 × 400 frame occurs at 78,026,023 at (200, 85) facing east. One new 16-cell column of tiles suffices. The verifier checks the padding and keeps the earlier proof.

There are two ways to finish, sharing the long replay.

* **Full tape.** At 80,668,928 the [comparison](GainFinish/Aligned.lean) checks the pose and every cell across the three-bit and four-bit encodings. Both frames are blank outside the same 416 × 400 box. `GainFinish.original_bridge` closes the original 78,571,776-move obligation before the [147-move suffix](GainOnly/Terminal.lean). `GainFinish.terminal` gives the complete entrance tape. `GainFinish.verified` discharges the four-clock claim.
* **Guard and probes.** The [guarded approach](GainFinish/Eligibility.lean) independently reaches 80,669,013 and passes the 37-site test. This is the first time the head is at a guard-forbidden site. The guard covers departures strictly before the stopping time. `GainFinish.stop` shows this stopping time is unique, and `GainFinish.verified_by_probes` applies the [62-move argument](GainTwentyFour/Guard.lean). Of the [729 possible observation sequences](GainTwentyFour/Classes.lean), the actual one has zero-based index 364. The equality of poses and readings holds at every subsequent step.

## Why the count is 194

A probe departure counts when the head leaves the site, including a write that resets its phase to zero. The [new log](GainFinish/Shared.lean) uses times relative to 75,497,472. Its [verification](GainFinish/Eligibility.lean) restricts every exception to a single move and checks the head at that instant. All other stages exclude the entire watched region. `GainFinish.ranks` combines both logs to recover the count at every probe for any prefix through 80,669,013.

| Probes | Earlier lower bound on additional departures | Actual additional departures |
|---|---:|---:|
| 31 fixed phases | 176 | 176 |
| Six right turns | 12 | 18 |
| All 37 sites | 188 | 194 |

The [edge and turn constraints](GAIN-SEVENTY-TWO.md#why-at-least-188-more-probe-departures-are-necessary) fix the entire vector of 31 counts at this budget. The six extra departures all occur in the stripe x = −168, y = 94…99. Every stripe site has three visits and phase three. The passes go down, down, then up. The second descent starts 1,176 moves after the first. [All 18 times](GainFinish/Passes.lean) are exact from blank. There were 37 probe departures before the new segment, 149 more before the 147-move suffix and 45 more before the approach test, giving **231 in all**.

## Two finite matches

The following comparisons include the failed positional comparison immediately before and after each interval. Both compare actual states on the blank orbit. The half-turn acts on positions and headings only.

| Comparison | First pair of positions | Position matches | Pose matches | Matching turns | Equal phases on matched positions |
|---|---|---:|---:|---:|---:|
| Two descents, same sites | 80,667,749 and 80,668,925 | 16 | 15 | 14 | 0 |
| Ascent and descent, half-turn about (−168, 97) | 80,669,000 and 80,669,012 | 13 | 12 | 11 | 0 |

In both rows the first matched position has a different incoming heading after the indicated comparison. The next pose begins the run of matching turns. The final matched pose turns differently, breaking positional agreement one move later. In the first row the second phase is always one higher. These finite runs illustrate how a phase mismatch can precede the first unequal turn by many steps. They make no claim of a new highway.

The [comparison predicates](GainFinish/Comparisons.lean) are checked in `GainFinish.parallel_passes` and `GainFinish.half_turn`. The reusable [inverse transition](GainFinish/Rewind.lean) looks back three moves and one move respectively from existing checkpoints. Move back along the incoming heading, undo the increment at that cell, then undo the recovered turn. `rewind_iff` proves the equivalence of forward and backward replay for arbitrary valid cyclic-word states. `around_sound` transports a finite test of two snapshots and their surroundings to the actual walk. This complements the [earlier local argument](GainSixteen/Reverse.lean), which needs phase bounds only on a footprint.

## Verification

From `studies/atlas-cohort`, run

```sh
lake build GainFinish
python3 verify_gain_finish.py
```

To import only the inverse and finite comparison lemmas, use `import GainFinish.Rewind`. The full study uses `import GainFinish` and the namespace `AtlasFrontier.GainFinish`.

The [audit](verify_gain_finish.py) regenerates 330 source files, including 326 replay blocks, and checks 567 declarations against the allowed axioms. A single-cell simulator reconstructs the departure log. A C++ replay compares complete tapes at twelve endpoints with the Lean snapshots. Add `--atlas PATH` for the pinned highways CSV, `--golly DIRECTORY` for `run-<clock>/state.json` files at the twelve times in `ENDPOINTS`, or `--fresh` to replay the full import closure. A cold build or full replay includes the long history of earlier checkpoints.

Golly 5.0 resumed its previously validated 75,497,472 state. Its twelve endpoints, including that checkpoint, agreed with independent Swift TurmiteCore and C++ runs from blank. Endpoint comparisons include coordinates, heading and the full nonzero phase field. Golly’s population does not measure departure history. The counts of nonzero sites below are numerical checks.

| Moves | Head | Nonzero sites |
|---:|---|---:|
| 75,497,472 | (2, −18) south | 102,015 |
| 78,026,023 | (200, 85) east | 102,376 |
| 80,668,928 | (−168, 98) south | 103,287 |
| 80,669,013 | (−169, 100) west | 103,288 |
| 80,669,024 | (−168, 94) south | 103,294 |
| 80,669,025 | (−169, 94) west | 103,294 |
| 80,669,075 | (−170, 95) west | 103,298 |
| 80,669,123 | (−170, 93) west | 103,306 |

## Attribution

Liam Welsh’s [pinned Turmite Highway Atlas record](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/07/LLRRLLR.md) supplies the first three clocks, period, drift and earlier credits. It identifies [Langton’s Ant Project rule 76, highway 45](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=76&fields=895), dated 19 April 2019, and Tim McNamara’s [certificate for the mirrored spelling RRLLRRL](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L87). The rectangle criterion is McNamara’s. The [source record](../../NOTICE.md) credits the underlying chronological visit and multicolour rank arguments. The contribution here is the completed Lean proof from blank, the exact probe history and the two local comparisons.
