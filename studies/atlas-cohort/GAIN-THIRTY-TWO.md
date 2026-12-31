# LLRRLLR through 33,554,432 moves and a one-tile entrance test

[Lean entry point](GainThirtyTwo.lean) · [Bit lower bound](GainThirtyTwo/Bits.lean) · [Masked checker](GainThirtyTwo/Mask.lean) · [Previous checkpoint](GAIN-TWENTY-FOUR.md)

**Lean verifies 33,554,432 moves from blank.** The proposed entrance at 80,669,075 remains open. A guarded continuation can now finish by comparing the pose and 90 bits of one tile. Every one of these bits is necessary in the individual bit query model below.

## The blank run

The [three-bit replay](GainThirtyTwo/LLRRLLR.lean) adds 8,388,608 moves in 4,098 intervals. At the two new first exits, the ant may land outside its frame. The frame grows before the next departure.

| Completed moves | Landing and heading | Next frame |
|---:|---|---:|
| 28,581,052 | (68, 160) north | 352 × 352 |
| 32,035,818 | (31, −177) south | 352 × 368 |

The [growth theorem](GainThirtyTwo/Growth.lean) now covers all 21 changes on the original tile grid. A single aligned frame for the entire prefix needs at least five extra tiles each on the left, right and top, six below and three bits per cell. These bounds suffice.

At the checkpoint the ant faces **north at (18, 36)**. The [82,611 nonzero cells](GainThirtyTwo/Variants.lean) span x = −165…180 and y = −179…167. The [smallest lossless frame](GainThirtyTwo/Endpoint.lean) is 346 × 347. With whole tiles it is 352 × 352, with 42 origins given by x = −171…−165 and y = −184…−179.

## A sharp bound for the guarded test

At the approach the required pose is (−169, 100) facing west. In the quadrant x ≤ −169 and y ≥ 90, every cell outside [the 31 sampled sites](GainTwentyFour/Sample.lean) must be blank. The verified prefix stays east of that quadrant. The guard on the remaining moves must still be proved.

For valid phases and this pose and clear region, [the earlier theorem](GainTwentyFour/Approach.lean) identifies exactly which tapes reach the entrance target 62 moves later. The 31 phases must match, and six sites in the adjacent column must each have phase 2, 3 or 6.

* One middle bit identifies the right-turn set {2, 3, 6} because phase 7 is invalid.
* Nine of the 31 fixed digits are 3, 5 or 6. Checking both set bits determines each of them for the same reason.
* Each of the other 22 digits needs all three bits.

That gives **6 + 18 + 66 = 90**. [Lean proves](GainThirtyTwo/Bits.lean) that, on every accepting input, a list of individual phase-bit observations certifies success exactly when it contains those 90 bits. Flipping any one gives a valid rejecting tape with the same pose and clear region. This quantifies over all valid guarded tapes. It gives no lower bound for proving reachability from blank or for the number of machine instructions.

The stricter [111-bit word](GainThirtyTwo/Projection.lean) retains the actual phases. On successful tapes this word identifies exactly one of the 729 future observation sequences. The [capture checker](GainThirtyTwo/Capture.lean) proves the supplied late tape produces `0x36db6912e5889646471ac438d821` after 85 guarded moves. During replay the checker still maintains the board. Its terminal comparison needs only the pose and selected bits.

## One tile instead of three

On the existing 416 × 400 layout the probes require [exactly three tiles](GainThirtyTwo/Tiles.lean), keys 469, 470 and 496. A [400 × 400 frame](GainThirtyTwo/Alignment.lean) with origin (−191, −198) puts all 37 in tile 451. Lean finds 56 such origins covering the numerically predicted approach bounds. It proves the [single masked comparison](GainThirtyTwo/Mask.lean) exact on valid input and gives a counterexample with phase 7. Validity follows from replay from blank.

| Further moves | Destination | Remaining obligation |
|---:|---:|---|
| 47,114,496 | 80,668,928 | Equal the [supplied full tape](GAIN-ONLY.md) |
| 47,114,581 | 80,669,013 | Guarded departures, pose and partial test |
| 47,114,643 | 80,669,075 | Terminal frame, six masks and [one extra phase](GAIN-SIXTEEN.md) |

Any route would imply the four predicted onsets at 80,669,024, 80,669,025, 80,669,075 and 80,669,123. The next predicted exits are west at 41,914,193 and east at 42,069,243. After the westward expansion, frame containment alone no longer guarantees the guard.

## Reproduction

From this directory, build the local mathematics separately or run the [full audit](verify_gain_thirty_two.py).

```sh
lake build GainThirtyTwo.Mask
python3 -B verify_gain_thirty_two.py --forecast
```

The audit regenerates the certificates, checks axioms and compares complete tapes with C++. Options include `--atlas PATH` for the pinned CSV, `--golly DIR` for archived `DIR/run-<clock>/state.json` files and `--fresh` for full dependency replay. C++ agrees with the prior Golly 5.0 and Swift comparisons at six prefix clocks and 17 later samples. The canonical digest at 33,554,432 is `302103db4863de3d77f2891d955eaa0fb17e8a62e789adf8d89ce218f7e57a65`. These are endpoint comparisons. The guard uses departure history separately.
