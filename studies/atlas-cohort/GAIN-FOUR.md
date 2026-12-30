# Seven frame exits for LLRRLLR

[Lean entry point](GainFour.lean) · [Prefix proof](GainFour/LLRRLLR.lean) · [Frame theorem](GainFour/Growth.lean) · [Earlier north-edge gain](GAIN-ONLY.md)

**Lean now verifies 4,194,304 moves from blank.** The [original 2,097,152-move proof](GainOnly/LLRRLLR.lean) supplies the first half. The extension uses 135 blocks split at seven first exits. The proposed highway remains conditional. A further **76,474,624 moves** separate the new endpoint from the verified 147-move terminal segment.

## Exactly when each margin must grow

At clock *t* the head has landed after *t* moves. The landing may lie outside the replay frame because only the first *t* departures have written to the substrate. The next move requires space for that landing.

The initial frame spans x = −88…103 and y = −96…95. Each added row or column is 16 cells thick. The [growth theorem](GainFour/Growth.lean) characterizes **every** whole-tile extension of this initial frame and every length *n* through 4,194,304. All *n* departures fit exactly when the chosen margins meet every requirement in the table whose clock is strictly less than *n*.

| Landing clock | Cell | Heading | Required margin from the initial frame |
|---:|---|---|---|
| 2,617,493 | (−89, −10) | West | 1 column west |
| 2,642,843 | (104, 21) | East | 1 column east |
| 2,870,122 | (13, −97) | South | 1 row south |
| 3,093,712 | (−10, 96) | North | 1 row north |
| 4,086,187 | (120, 15) | East | 2 columns east |
| 4,167,242 | (25, −113) | South | 2 rows south |
| 4,180,569 | (−105, 12) | West | 2 columns west |

Each row follows from a verified trajectory ending at its first outside cell. The next interval begins at the same mathematical state in the enlarged frame. For example, the second east column is necessary at 4,086,188 moves even if all other margins have already been expanded.

## The endpoint in three frames

At 4,194,304 moves the head is at (32, 84), facing south. The [checked count](GainFour/Variants.lean) is 34,395 nonzero phases. Four occupied cells force every exact rectangular encoding to span at least 229 columns and 223 rows. The [endpoint proofs](GainFour/Endpoint.lean) compare the complete states.

| Frame | Cell dimensions | Whole tiles | Purpose |
|---|---:|---:|---|
| Original alignment | 256 × 240 | 240 | Minimum padding of the initial frame |
| Shifted origin (−105, −114) | 240 × 224 | 210 | Minimum whole-tile dimensions for the endpoint |
| Common terminal frame | 416 × 400 | 650 | Resume in the existing entrance checker |

The shifted frame saves 30 tiles for the endpoint. The growth theorem separately describes earlier writes in frames preserving the original alignment.

## What remains to prove

Import `GainFour` in this study. The reusable [`residual_iff`](GainFour/Logic.lean) moves a remaining state equality between any two verified checkpoints. It imposes no common storage format. Its specialization [`bridge_iff`](GainFour.lean) proves equivalence of the old 78,571,776-move premise and the new 76,474,624-move `Bridge`. The theorem `bridge_local` permits continuing in the smaller replay frame.

A proof of `Bridge` reaches the proposed tape at 80,668,928. Then `GainFour.verified` reuses the [terminal, position, pose, observation and rectangle proofs](GAIN-ONLY.md) for the four proposed starts. For the gain alone, `GainFour.masked` allows an alternative direct route of 76,474,771 moves to the observation clock. It accepts any complete endpoint passing the original pose and [six masked tile checks](GainOnly/Mask.lean).

## Verification

From this directory run

```sh
python3 -B verify_gain_four.py
lake env leanchecker --verbose GainFour
```

The [audit](verify_gain_four.py) regenerates the proposed checkpoints, checks theorem axioms and compares full tapes with the independent C++ replay. Each old frame rejects one additional move. Each new frame accepts it and matches the independently computed state. The checker also rejects a missing board and an altered heading. Pass `--fresh` for kernel replay of the full import closure, `--atlas PATH` for the pinned Atlas CSV, or `--golly DIR` for canonical bridge states under `DIR/run-<clock>/state.json`.

Golly 5.0 RuleLoader, the Swift CPU and the C++ replay agreed on all 16 complete endpoints, including both sides of each change and the two ends of the extension. The canonical Golly digest at 4,194,304 is `160325045144863907301f9eb7050f1e891f5a619465b970ec341dd1dc42fa57`. These comparisons concern the head and substrate. The first-exit proofs supply the historical bounds.

**Numerical outlook.** From the final replay frame, the next two predicted exits through 8,388,608 are north at 4,902,580 and east at 7,530,411. The [unit-step replay](replay_frontier.cpp) gives the first off-frame writes one move later in each case. Both predictions require separate Lean checks.
