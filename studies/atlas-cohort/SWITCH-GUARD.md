# A smaller entrance test for the single-rule corner switch

[Proof](SwitchGuard.lean) · [Sector lemma](SwitchGuard/Sector.lean) · [Transfer API](../../docs/GuardedReplay.md) · [Previous result](OPPOSITE.md) · [Audit](verify_switch_guard.py)

**The corner switch remains conditional from blank.** For `LLLRLLRRLLLLRRR` a successful entrance at *T* = 62,357,192 implies a least positional period of 124 and drift (2, −2). The [schedule](Opposite/SwitchSchedule.lean) and [corner tests](Opposite.lean) then give the following complete list of interrupted multipliers.

| Lag | Offsets of the interrupted starts from T | Corner | Failed starts |
| ---: | --- | --- | ---: |
| 124 | [8, 122) | Northeast | 114 |
| 496 | [273, 357) | Southwest | 84 |
| 620 | [149, 357) | Southwest | 208 |

At offsets 8 through 121 no lag passes the rectangle test. All positive multiples of 124 work simultaneously from offset 357. Under this entrance, neither the northeast nor the southwest corner of the original rectangle witnesses every gap onset.

**Update.** The [next checkpoint and exact corner lifetime](SWITCH16.md) leave 44,311,437 moves open. The table below records the earlier stage.

## The missing part

| Physical times | Moves | Evidence |
| --- | ---: | --- |
| 0 to 4,194,304 | 4,194,304 | Lean from blank, checking every departure |
| 4,194,304 to 8,388,608 | 4,194,304 | Lean from the same state after [changing frame](SwitchGuard/Reframe.lean) |
| 8,388,608 to 61,587,456 | **53,198,848** | Numerical simulation only |
| 61,587,456 to 62,357,120 | 769,664 | Lean from a projection of the proposed cut |
| 62,357,120 to 62,357,192 | 72 | Lean from the [sample and clear sector](Opposite/Approach.lean) |

The [root theorem](SwitchGuard.lean) joins both ends assuming `Middle`. That proposition requires only a continuation from the checked 8,388,608 state. The 53,198,848 moves remaining equal 3,247 blocks of 16,384. None of the numerical proposals discharges that proposition.

## What is needed at the cut?

At 61,587,456 the predicted pose is (−44, −510) facing north. The proposed full board has 4,677 nonzero tiles. The suffix checks a mask covering 1,090 tiles, of which 676 contain nonzero phases in the projection. The remaining selected tiles must match too. The [handoff](SwitchGuard/Handoff.lean) works on an arbitrary target tape with the correct pose and allowed digits. The verifier guards every suffix departure with the same mask, so data deleted from the numerical source cannot affect the replay.

Two routes now lead to the entrance.

* **Continue in the narrow frame.** The 69 × 76 tile grid spans x from −561 through 542. Throughout a successful replay in this frame, every departure has x ≤ 542. The [narrow probe](SwitchGuard/Narrow.lean) compares just 1,059 tiles at the cut, since all 31 other selected tiles in the wider frame are fresh. Lean tested a [proposed input](SwitchGuard/Candidate.lean). Changing its heading or erasing a required nonzero tile fails the test. Erasing an unneeded nonzero tile preserves it.
* **Use a different proof of the endpoint.** The theorem `state_only` removes all intermediate restrictions. At the cut, establish the required pose and allowed digits and show that the southeast sector is zero. The intervening path may go outside our chosen storage. Alternatively go directly to 62,357,120 and use `last72` with a pose, 154 digits and 106 zero tiles in the specified 71 × 76 frame. A proof that the snapshot decodes to the actual blank trajectory is still required.

The independent numerical run finds the first departure at x ≥ 543 at move 61,595,957, at (543, 350). This is 8,501 moves after the cut. The first two departures in the sector are both at (543, 302), at moves 62,357,129 and 62,357,133. They fall inside the separately checked final 72 moves.

## What writes the two northeast obstructions?

The [landing proof](SwitchGuard/Landing.lean) accounts for every visit to both sites on the **infinite** path given a successful narrow-frame continuation and probe. At lag 124 the following sites obstruct the northeast corner during successive parts of the same interruption.

| Site | Only two departures | Phase afterwards | Offsets at the corner from T | Starts |
| --- | --- | ---: | --- | ---: |
| (542, 302) | 62,357,128 and 62,357,132 | 2 | [8, 38) | 30 |
| (543, 302) | 62,357,129 and 62,357,133 | 2 | [38, 122) | 84 |

At the cut, the reduced input already specifies the 848 digits in the adjacent column at x = 542 from y = −545 to 302. They are all zero. For the eastern site, `Middle` suffices on its own. For the western site we use one extra fact, that the column is also zero below the frame. This follows automatically from the narrow-frame continuation. The closed southeast region beginning at x = 542 thus had no departures before the cut.

During the next 769,664 moves the [stricter guard](SwitchGuard/NoWest.lean) excludes (542, 302) individually and the sector beginning at x = 543. The larger region need no longer be clear. At the end of this replay the numerical path has already reached (542, 249). During the final 72 moves, the only departures in the larger region are the four listed above. On the infinite tail both sites are outside the path because *x + y > 842*. The [corner proof](Opposite/SwitchCorners.lean) ties the surviving phase at each to its exact interval. The western cell still clashes when the eastern cell becomes the corner. [Counting all mismatches](Opposite/Patches.lean) gives 30 + 2 × 84 = 198 unequal comparisons in the original rectangle. The handover stays on the northeast edge. The change to southwest is a separate change of **lag**.

## When zero really does certify no visits

A single zero digit can hide any whole number of cycles. There is a stronger statement for **an entire quadrant**, including its edges. For a blank start, a word containing both turns, and initial and final positions outside the quadrant, some departure there occurs if and only if some final digit there is nonzero. This works for any of the four orientations and any set closed under moving farther in the two chosen directions.

For the southeast case, suppose such a departure occurred. Among those departure sites choose one maximising *x − y*. Arriving from the east or south or leaving in either of those directions would contradict maximality or the endpoint condition. On the square lattice the incoming axis at a site is fixed by parity, because the ant turns a quarter turn at each move. Thus every visit to this extremal site requires the same turn. Its phase cannot have made even one full circuit of a word containing both turns. Some final digit survives.

The [library theorem](../../docs/Corner.md) covers all four orientations. The [specialisation](SwitchGuard/Sector.lean) applies the general lemma to x ≥ 543 and y ≤ 302. In the stated storage frame this sector occupies two complete tile columns and 53 rows. All other cells of the sector lie outside the decoded frame and are zero by definition. `gate` accepts the reduced terminal example and rejects both a wrong heading and a nonzero digit in the most distant tile row.

## Cost and reproduction

Nine groups of snapshots cover the opening and the approach. The [generator](generate_switch_guard.py) shares a subtree only when its packed value and both children agree. Within-group sharing reduces 18,310,610 occurrences of nonempty tree nodes across 10,052 stored snapshots to 796,887 written nodes. This measures the syntax of the replay inputs, excluding the two standalone frame tests. The 559 blocks contain 10,043 intervals. Lean checks the proposed states independently of the generator.

One 1,024-move reduction starting at 6,374,400 took 238 seconds of the 263 seconds of type checking reported for its block. The [generator](generate_switch_guard.py) now adds three local checkpoints by applying a total of 23 tile writes to the interval’s starting board. Four 256-move proofs compose to the same theorem. The reported type-checking time for the block fell to 25.4 seconds. This is a single diagnostic comparison on an M2 under varying load. A second slow block ending at 7,389,184 uses 256-move intervals throughout. Across both blocks the node totals count literal nonempty nodes and exclude 244 tile writes.

On an M2, a pilot compared two successive 1,024-move checks from each of two starts. These are user CPU seconds for a single additional run under load, after compiling the same input data separately. Timings include starting Lean. They justify trying the kernel decision procedure in the campaign. They do not establish a general speedup.

| Start | Ordinary moving window | Guard with kernel decision | Guard by conversion |
| --- | ---: | ---: | ---: |
| 0 | 2.61 | 2.82 | 9.70 |
| 61,587,456 | 2.53 | 2.81 | 6.48 |

Run these commands from `studies/atlas-cohort`. A fresh replay includes the imported proofs and may take considerable time.

```sh
python3 -B verify_switch_guard.py --benchmark
python3 -B verify_switch_guard.py --numerical --fresh
```

```lean
import SwitchGuard
open AtlasFrontier.SwitchGuard
#check extended
#check state_only
#check thin_bridge
#check entrance
#check last72
#check switches
#check east_history
#check both_histories
```
