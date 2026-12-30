# A north-edge gain for LLRRLLR

[Lean entry point](GainOnly.lean) · [Two-cell test](GainOnly/Boundary.lean) · [Six tile checks](GainOnly/Mask.lean) · [Earlier wrap study](WRAP-CASES.md)

**The gain is proved under the existing entrance hypothesis. The blank-board proof is still open.** For the proposed clock of 80,669,075, Lean verifies the first 2,097,152 moves from blank and a separate segment of 147 moves ending at the entrance. Connecting those segments requires a proof for the middle 78,571,776 moves.

## What changes at the wrap

Take the observation onset *T* and form the tight rectangles of 204 consecutive departures starting at *T − 1* and *T*. The earlier rectangle covers x = −177…−169 and y = 90…96. The dropped cell (−169, 95) stays inside the new rectangle. The appended cell (−171, 97) extends the north edge by one row.

One period later the corresponding slide is the wrap from offset 203 to 204. The west, east and south edges remain −179, −171 and 92. The north edge increases from 98 to 99. The [Lean proof](GainOnly/Boundary.lean) applies [`wrap_test`](WrapCases/Boundary.lean) to these two cells. It certifies the coordinates and all four tight rectangles for **any** positive *T* satisfying [`Arrival T`](WrapCases/Gain.lean). It uses only the first and last tight windows of the recorded period. The [earlier eight-run result](WrapCases/Third.lean) separately accounts for the missing ninth run.

## Four clocks under one remaining premise

The [sparse comparison](GainOnly/Onsets.lean) checks the failed positional alignment at 80,669,023, agreement of position alone at the next move, the following 50 paired poses, and the unequal final pre-onset readings. It combines these facts with the [local translation proof](WrapCases/Gain.lean) and Tim McNamara’s translated-cycler rectangle criterion.

| First start allowing some positive lag | Move |
|---|---:|
| Position | 80,669,024 |
| Pose | 80,669,025 |
| Observation | 80,669,075 |
| Rectangle | 80,669,123 |

Import `GainOnly` and use `AtlasFrontier.GainOnly.verified` with a proof of [`Bridge`](GainOnly/Padded.lean). The result has type `Short62.Proved claim`. The [all-lag interface](Short62/Spectrum.lean) gives the permitted lags and drifts, including the least lag 204 and drift (−2, 2). The conditional rule stays outside the verified blank census.

* The [prefix](GainOnly/LLRRLLR.lean) uses 128 blocks of 16,384 moves, each split into 1,024-move segments. [Padding](Continue/Bridge.lean) preserves all phases, position and heading while enlarging the checkpoint from 192 × 192 to 416 × 400 cells.
* `Bridge` requires that the mathematical walk from the padded checkpoint reaches the complete proposed tape at move 80,668,928. An exact endpoint equality suffices. There is no additional restriction on intermediate departures.
* The [terminal proof](GainOnly/Terminal.lean) starts at that proposed tape. It checks the next 147 moves, the west-facing head at (−170, 95), and agreement on the infinite forward sweep.

## Reusing the entrance test

[The generic theorem](GainOnly/Mask.lean) `masked_entry` takes a whole-state equality at the final clock, a cutoff for the forward sweep, a checked list of masks and their successful comparisons. It works with arbitrary sparse endpoints. Each mask selects bits in a 16 × 16 tile. Lean checks that every required digit is fully covered and has the requested value. Cells beyond the cutoff vanish both in the proposed entry and in the decoded endpoint.

For this padded frame, 16 copies suffice. The sweep yields 1,510 comparisons before deduplication and 558 distinct cells. [Six masked tile lookups](GainOnly/Tape.lean) cover all of them, including the required zeroes. The counts concern endpoint reads. They do not measure total proof time or reduce the number of moves in the missing middle. A proof reaching the final clock directly can use `at_clock` with a different endpoint that passes the same checks.

## Reproduction

From this directory, build the conditional geometry alone or run the full audit.

```sh
lake build GainOnly.Boundary
python3 -B verify_gain_only.py
```

The [audit](verify_gain_only.py) regenerates the proposed tapes and prefix sources, checks axioms, rejects a changed heading, a changed in-sweep digit and a missing mask, and compares all three packed tapes against an independent C++ replay. Use `--fresh` for a fresh kernel replay, `--atlas PATH` for the pinned Atlas CSV at revision `538579e`, and repeated `--golly PATH` arguments for canonical Golly bridge state files.

Independent Golly 5.0 RuleLoader runs from blank, resumed at exact physical checkpoints, matched the Swift CPU and C++ runs on the complete substrate and head at the following endpoints. The last column gives the SHA-256 digest of the canonical bridge state.

| Move | Head | Nonzero cells | SHA-256 |
|---:|---|---:|---|
| 2,097,152 | (42, 0) south | 20,653 | `f9aa3701c5e7c41b878c9578b05d9a014e8e84ad306c5b7b54e750a8dad14f27` |
| 80,668,928 | (−168, 98) south | 103,287 | `1d733265c591b21511424734d286e41f7fd34a182b6285c2b59d07b4f428cd6f` |
| 80,669,024 | (−168, 94) south | 103,294 | `837a820929064338ba759f61fe47c515b128036c22459ed55f1f4127d565d60d` |
| 80,669,075 | (−170, 95) west | 103,298 | `9fa96dcc23403aeb8aac67fe8b758851619ea649b31e66c37a51fe3bb467058d` |

Golly measures endpoint support here. It supplies no visit history and cannot discharge the Lean bridge premise.
