# LLRRLLR through 25,165,824 moves and a 37-cell entrance test

[Lean entry point](GainTwentyFour.lean) · [Sample theorem](GainTwentyFour/Approach.lean) · [All four clocks](GainTwentyFour/Clocks.lean) · [Previous checkpoint](GAIN-SIXTEEN.md)

**Lean verifies 25,165,824 moves from blank.** The proposed entrance at 80,669,075 remains open. A separate result classifies the tapes that reach the entrance configuration after a particular approach. They give 729 observation sequences on one common path. Every successful finite tape has the same four onset times at every admissible lag.

## The blank run

The [three-bit replay](GainTwentyFour/LLRRLLR.lean) adds 8,388,608 moves and verifies all four predicted first exits. A clock counts completed moves. The ant may land outside the frame, which must grow before the next departure.

| Clock | Landing and heading | Next frame |
|---:|---|---:|
| 18,016,928 | (46, 144) north | 320 × 320 |
| 20,989,677 | (−153, −48) west | 336 × 320 |
| 21,595,974 | (33, −161) south | 336 × 336 |
| 24,713,723 | (168, −5) east | 352 × 336 |

[Lean classifies](GainTwentyFour/Growth.lean) all prefix lengths on the original tile grid. A full replay in a single aligned frame requires at least five extra tiles each on the left, right and bottom, four on top and three bits per phase. These bounds suffice.

At the checkpoint the ant faces **north at (0, 12)**. The [70,903 nonzero cells](GainTwentyFour/Variants.lean) span x = −155…168 and y = −165…154. The [smallest lossless encoding](GainTwentyFour/Endpoint.lean) needs 324 × 320 cells. Whole 16 × 16 tiles require 336 × 320 cells, with 13 possible origins from (−167, −165) to (−155, −165).

## An exact entrance test

Start at (−169, 100) facing west. In the quadrant x ≤ −169 and y ≥ 90, require phase zero everywhere except the 31 sampled sites below. Allow arbitrary phases from 0 to 6 elsewhere.

The [target](GainTwentyFour/Approach.lean) after 62 moves specifies the entrance pose and the entire infinite forward sweep of the entrance panel. Lean proves that the target is reached **if and only if** the 31 digits agree and the six sites at x = −168, y = 94…99 each carry any right-turn phase, 2, 3 or 6.

| y | x range inclusive | Phases in increasing x |
|---:|---|---|
| 94 | −173…−170 | `1122` |
| 93 | −174…−169 | `124543` |
| 92 | −175…−169 | `1260131` |
| 91 | −175…−169 | `1403516` |
| 90 | −175…−169 | `1404516` |

[Reverse replay](GainSixteen/Ray.lean) fixes the last 50 moves. Ten turn sequences could connect the required poses in the preceding twelve moves if the rule were ignored. [Tracking four phases](GainTwentyFour/Columns.lean) leaves only `LLRRLLRRLLRR`. Its twelve departures visit twelve distinct sites, six clear and six on the right-turn column.

The [37-site bound is sharp](GainTwentyFour/Minimum.lean). At every accepting tape, a list of individual readings certifies success over all tapes satisfying the initial conditions if and only if it includes all 37 sites. A single edit to any omitted digit can cause failure, even at one of the three zeros. This bound concerns individual readings with the pose and clear region given. It does not bound packed comparisons or proofs specific to the blank orbit.

## Same path, different observations

Set all unlisted phases to zero and vary the six column phases independently. [Exactly 729 of 117,649 assignments](GainTwentyFour/Family.lean) succeed. The positions and incoming headings agree at **every** clock. Readings at moves 11, 10, 7, 6, 3 and 2 recover the column from bottom to top. All readings agree from move 12 onward, although [the tapes stay different forever](GainTwentyFour/Classes.lean). Every successful approach with arbitrary exterior markings has a unique representative among these 729 seeds with identical poses and readings.

For every successful finite tape, [the four-clock theorem](GainTwentyFour/Clocks.lean) classifies every positive lag. The possible pairs are lag 204*m* and drift (−2*m*, 2*m*) for integers *m* ≥ 1.

| Initial tape | Position | Pose | Observation | Rectangle |
|---|---:|---:|---:|---:|
| Successful approach | 11 | 12 | 62 | 110 |
| [Supplied terminal tape](GainTwentyFour/Late.lean) | 96 | 97 | 147 | 195 |

The second row is measured from the proposed start of the terminal segment. [Lean checks](GainTwentyFour/Supplied.lean) its first 85 moves, the clear region and all 37 tests. The six right phases equal 3, giving representative 364. This result leaves the join from blank open.

### Why longer lags cannot advance the clocks

[A general comparison lemma](GainTwentyFour/Multiple.lean) applies to any translating observation tail. Once time *i + p* is on the tail of lag *p*, comparing move *i* to *i + p* gives the same positional, heading and phase answers as comparing it to *i + mp*. Here the observation onset is earlier than one period, so the lemma applies at every clock.

For the [seeded version](GainTwentyFour/Panel.lean) of Tim McNamara’s rectangle criterion a geometric argument is needed. Any rectangle starting at 62…109 must contain both the departure at 109, (−169, 93), and the one at 265, (−171, 97). It must therefore contain (−169, 95), where the phases fail to agree under translation. Its first translate lies in [a region of agreement](GainTwentyFour/Sweep.lean), x ≤ −170 and y ≥ 91. All further translates stay there, so no longer lag can remove the failure.

From move 110 the whole path stays in that quadrant. It contains a finite rectangle enclosing any chosen block of 204*m* departures. Agreement throughout the quadrant and finite support give the [overlap and blank-edge conditions](GainTwentyFour/Rectangles.lean). The rectangle may depend on both lag and start.

## What remains from blank

[Three alternative continuations](GainTwentyFour.lean) each imply the four-clock result from blank.

| Further moves | Destination | Required evidence |
|---:|---:|---|
| 55,503,104 | 80,668,928 | Equality with the supplied tape for the [last 147 moves](GAIN-ONLY.md) |
| 55,503,189 | 80,669,013 | [Guarded departures](GainTwentyFour/Guard.lean), approach pose and 37 site tests |
| 55,503,251 | 80,669,075 | Entrance frame, six masks and the [one-cell test](GAIN-SIXTEEN.md) |

The prefix stays east of the quadrant. [Guarded replay](../../TurmiteInterop/GuardedReplay.lean) preserves the clear region by excluding departures from forbidden sites. Three sampled sites return to phase zero numerically, so their departures must remain allowed.

The last turn of the descent changes (−168, 94) to phase 3, 4 or 0. It stays unchanged until entrance, supplying the earlier one-cell test. [An independent check](GainTwentyFour/Height.lean) needs only the entrance and y > 98 at 62 moves before it. Every two moves include one vertical step. The alternative branch with y = 93 at 52 moves before entrance cannot reach that row from above 98 in ten moves.

**Conditional on a continuation**, the four predicted onsets are 80,669,024, 80,669,025, 80,669,075 and 80,669,123. The next predicted exits are north at 28,581,052 and south at 32,035,818. The resulting frame would still exclude the quadrant through 33,554,432 moves.

## Reproduction

From this directory the first command checks the local mathematics separately. The [full audit](verify_gain_twenty_four.py) regenerates the certificates, checks theorem axioms and compares complete tapes against C++.

```sh
lake build GainTwentyFour.Clocks GainTwentyFour.Height
python3 -B verify_gain_twenty_four.py --forecast --seed-output /tmp/llrrllr-columns
```

Use a new seed directory. The audit accepts `--atlas PATH` for the pinned CSV, `--golly DIR` for states in `DIR/run-<clock>/state.json` and `--fresh` for full dependency replay.

Golly 5.0, Swift and C++ agreed at ten prefix clocks and 22 later samples, reusing earlier checks for unchanged forecast clocks. The canonical digest at 25,165,824 is `449d97248fa8a3b8a2d96f60c6afcd5ba963fbbb97e5d58b3fe4b707b01ddfa2`. Golly and Swift also agreed at ten clocks through 1,000 moves for each of four seeds. These comparisons cover sampled poses and tapes.
