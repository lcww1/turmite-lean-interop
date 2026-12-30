# LLRRLLR through 16,777,216 moves and a one-cell test

[Lean entry point](GainSixteen.lean) · [Reverse replay](GainSixteen/Reverse.lean) · [Two finite seeds](GainSixteen/SeedOnsets.lean) · [Previous checkpoint](GAIN-EIGHT.md)

**Lean verifies 16,777,216 moves from blank.** The proposed entrance at 80,669,075 remains open. A second result explains exactly what the entrance would tell us about the earlier motion. One phase immediately east of the entrance panel decides whether all four proposed onsets hold. Two finite seeds give a concrete example of why that extra information matters.

## What an entrance determines

Suppose the blank walk satisfies [the entrance condition](WrapCases/Gain.lean) at a time *T* ≥ 52. It fixes the head and the phases on the forward sweep of an 11 × 10 panel. The cell (−168, 94) lies outside that sweep.

The [reverse replay theorem](GainSixteen/Reverse.lean) applies to any cyclic turn word. When the terminal headings and translated positions agree, the last departure is determined by taking one step back along the heading. Reversing the phase increment at that cell identifies the turn and hence the preceding heading. For phases in range on the recorded footprint, this reverses the library’s [local replay theorem](../../TurmiteInterop/LocalReplay.lean) on every covered step.

For LLRRLLR the [panel fixes the preceding 50 moves](GainSixteen/Ray.lean). At *T* − 50 the ant is at (−169, 94), facing west. It just came from (−168, 94), which it never revisits during those 50 moves. The phase there at *T* identifies whether that last turn was right or left.

| Phase at (−168, 94) | Heading at *T* − 51 | Cell at *T* − 52 | Comparison with 204 moves later |
|---|---|---|---|
| 0, 3 or 4 | South | (−168, 95) | Position at *T* − 52 fails to align. At *T* − 51 only position aligns. |
| 1, 2, 5 or 6 | North | (−168, 93) | Position already aligns at *T* − 52 and heading aligns at *T* − 51. |

[Theorem `proved_iff`](GainSixteen/OneCell.lean) says that, given the entrance, the first row is necessary and sufficient for the full [four-clock claim](GAIN-ONLY.md). The proposed times for position, pose, observation and rectangle are respectively *T* − 51, *T* − 50, *T* and *T* + 48. The last uses the existing proof of Tim McNamara’s translated-cycler rectangle criterion. This equivalence makes no assertion that both branches occur from blank.

## Two finite seeds with identical readings from move 2

[The two seeds](GainSixteen/Seeds.lean) occupy a 12 × 10 panel. Both reach the entrance after 52 moves. Their entrance poses agree and their entire tapes differ only at (−168, 94). Lean proves that [all head positions, headings and phases read agree from move 2 onward](GainSixteen/SeedTail.lean).

At the least positional lag 204 with drift (−2, 2), [the exact first starts](GainSixteen/SeedOnsets.lean) are as follows.

| Entrance phase | Position | Pose | Observation |
|---|---:|---:|---:|
| 1 | 0 | 0 | 52 |
| 4 | 1 | 2 | 52 |

These are unconditional seeded examples. Their initial heads and markings differ. Neither seed serves as a blank-board certificate.

## Six first exits from blank

The proof reuses the previous [three-bit checkpoint](GainEight/Aligned.lean). Most checks span 2,048 moves. Two especially slow reductions were split into checks of 1,024 moves at [8,993,792](GainSixteen/Block8994816.lean) and [12,751,872](GainSixteen/Block12763136.lean) without changing any other block. Each row is the first landing outside the current frame. The next move requires 16 additional rows or columns in the indicated direction.

| Landing time | Cell | Direction |
|---:|---|---|
| 8,425,289 | (−121, −38) | West |
| 8,433,486 | (23, −129) | South |
| 11,956,332 | (−32, 128) | North |
| 13,977,351 | (152, 11) | East |
| 15,037,997 | (−137, −44) | West |
| 15,508,486 | (49, −145) | South |

[The growth theorem](GainSixteen/Growth.lean) classifies the margins and bit widths that suffice for every prefix through 16,777,216. With the original tile alignment the complete run needs 320 × 304 cells and at least three bits. At the endpoint the ant faces south at (42, 70) with 58,498 nonzero phases. The [smallest lossless endpoint rectangle](GainSixteen/Endpoint.lean) is 299 × 290, spanning x = −141…157 and y = −149…140. A minimum whole-tile encoding needs 304 × 304 and admits 90 origins.

## What remains open

* `Bridge` requires another 63,891,712 moves to the previously proposed full tape at 80,668,928. The final 147 moves from that tape are already verified.
* `MaskedBridge` instead allows 63,891,859 moves to any three-bit terminal snapshot passing the pose, six tile comparisons and extra digit. [The converse mask check](GainSixteen/ExactMask.lean) rules out hidden comparisons beyond the entrance scope. [The exact condition](GainSixteen/Condition.lean) requires the final support to fit the 416 × 400 frame. It places no frame bound on the intervening moves.

The C++ replay predicts six more exits by 33,554,432 moves at 18,016,928, 20,989,677, 21,595,974, 24,713,723, 28,581,052 and 32,035,818. A further six exits reach the 416 × 400 frame at 78,026,023. The proposed entrance has phase 4 at the extra cell. These later clocks are numerical predictions.

## Reproduction

From this study directory, the small seeded result can be checked separately. The full audit regenerates 518 replay blocks, checks theorem axioms, tests altered masks and headings, and compares complete tapes against C++. The optional forecast checks the 28 later numerical states.

```sh
lake build GainSixteen.SeedOnsets
python3 -B verify_gain_sixteen.py --forecast --seed-output /tmp/llrrllr-seeds
lake env leanchecker --verbose GainSixteen
```

The seed output directory must be new. The [audit](verify_gain_sixteen.py) writes canonical Golly bridge inputs for both certified seeds. It also accepts `--atlas PATH` for the pinned CSV, `--golly DIR` for bridge states in `DIR/run-<clock>/state.json`, and `--fresh` for fresh kernel replay.

Golly 5.0 RuleLoader, the Swift CPU and C++ matched at all 20 blank-run checkpoints and 28 later probes. The canonical digest at 16,777,216 is `d6e70769e154f1c0f8accec0788641189a4ff690f45e414f70ddafb12ee462c6`. Golly and Swift also agreed at nine checkpoints per finite seed through 1,000 moves. These comparisons check head and substrate at sampled times. Lean supplies the claims about departure history and infinite tails.
