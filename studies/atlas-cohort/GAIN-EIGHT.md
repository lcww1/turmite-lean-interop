# LLRRLLR through 8,388,608 moves

[Lean entry point](GainEight.lean) · [Two new exits](GainEight/LLRRLLR.lean) · [Replay criterion](GainEight/Criterion.lean) · [Previous seven exits](GAIN-FOUR.md)

**Lean verifies 8,388,608 moves from blank.** Both predicted exits occur at the proposed clocks. The same proof also establishes that the complete replay succeeds with three bits per cell. The north-edge gain and four onset times [remain conditional](GAIN-ONLY.md). A further **72,280,320 moves** separate the new checkpoint from the verified terminal segment.

## The next two frame changes

The previous frame spans x = −120…135 and y = −128…111. A move writes its departure cell. The head may land outside the frame on the last move, and the following move then needs more space.

| First outside landing | Cell and heading | First move requiring the new margin | Change |
|---:|---|---:|---|
| 4,902,580 | (−30, 112) north | 4,902,581 | Add 16 rows north |
| 7,530,411 | (136, 19) east | 7,530,412 | Add 16 columns east |

[The growth theorem](GainEight/Growth.lean) incorporates the seven previous exits. It gives necessary and sufficient margins for every prefix length through 8,388,608. From the original 192 × 192 frame, the full walk needs at least two tile columns west, three east, two rows south and two north. The resulting frame is 272 × 256 cells.

## When a replay can use fewer bits

Import `GainEight.Criterion` for the reusable result. For any word and sparse initial snapshot, `run_iff` and `moving_iff` say that execution succeeds exactly when every departure lies inside the frame and every newly written phase fits the bit budget. Equivalently, `states_iff` requires the departure bound and a lossless encoding of every intermediate state in the same frame.

[For LLRRLLR](GainEight/Bounds.lean), the first writes of phases 1, 2 and 4 occur on moves 1, 5 and 13. The minimum uniform width is therefore one bit for moves 1–4, two for prefixes of 5–12 moves and three thereafter. The [four-bit certificates](GainEight/LLRRLLR.lean) provide the departure bounds. The theorem `three_bits` derives successful three-bit execution without requiring a second long chain of checkpoints.

At 8,388,608 moves the head is at (10, 16) facing north. There are 43,810 nonzero phases, including a 6 at (−1, −1). [The endpoint classification](GainEight/Endpoint.lean) covers every sparse rectangular encoding. Its frame must contain x = −120…137 and y = −127…122 and must have at least three bits per cell. These conditions suffice. The smallest rectangle is 258 × 250. Whole tiles require 272 × 256, with exactly 105 possible origins.

## Resuming the proof

* `GainEight.aligned_replay` supplies a [concrete three-bit checkpoint](GainEight/Aligned.lean) on the current grid for further segments or padding.
* `bridge_iff` removes exactly 4,194,304 moves from the old premise. `bridge_compact` permits restarting from the [smallest three-bit rectangle](GainEight/Variants.lean).
* With `Bridge` proved, `verified` reuses the last 147 moves and all four clocks. For the gain alone, `masked` permits a direct run of 72,280,467 moves from the compact checkpoint to any terminal tape passing the original pose and [six masked comparisons](GainOnly/Mask.lean).

## Verification

Run the [audit](verify_gain_eight.py) and module-by-module kernel replay from this study directory.

```sh
python3 -B verify_gain_eight.py
lake env leanchecker --verbose GainEight
```

The audit regenerates checkpoints, checks theorem axioms and compares full tapes with a C++ replay. It tests the three bit thresholds, both old-frame rejections and both enlarged-frame continuations. Optional flags are `--fresh` for a fresh kernel replay, `--atlas PATH` for the pinned CSV and `--golly DIR` for canonical bridge states at `DIR/run-<clock>/state.json`.

Golly 5.0 RuleLoader, the Swift CPU and C++ agreed at the two endpoints and at both clocks in each table row. The canonical Golly digest at 8,388,608 is `ea456465588a75d1c6786ea49991979009b28844c0179926d41bd8f270b806e7`. These checks compare the complete head and substrate. Lean supplies the bounds on departure history.

**Numerical outlook.** From the aligned grid the next exits are predicted just 36,681 and 44,878 moves after the new endpoint, west at 8,425,289 and south at 8,433,486. The [unit-step replay](replay_frontier.cpp) predicts four more through 16,777,216, at 11,956,332, 13,977,351, 15,037,997 and 15,508,486. Golly and Swift matched the landing and following state at each clock. These predictions remain outside the Lean proof.
