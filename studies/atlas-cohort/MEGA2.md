# A verified walk from blank to move 2,097,152

[Lean continuation](Mega2/LLRRRRLRRLRLRLRR.lean) · [Endpoint bounds and tests](Mega2.lean) · [Previous control](MEGA.md) · [Four priorities](PROGRESS.md)

At **2,097,152 moves** from blank, the ant for `LLRRRRLRRLRLRLRR` is at **(−2, 20), facing north**. Lean identifies the whole infinite tape at that instant. The [first 1,048,576 moves](MEGA.md) enter the proof once, through `Mega.LLRRRRLRRLRLRLRR.replay`. Replacing this earlier prefix in the schedule adds 1,048,576 proved moves for the same spelling. The proposed entrance at move 102,375,435 still needs **100,278,283 moves** and a successful entrance check.

## Four first exits

Each move writes its departure cell. A segment can end with the head just outside the frame. [The horizon theorem](Mega2.lean#L16-L22) states, for each frame and every *n*, that all writes in the first *n* moves from blank fit exactly when *n* is at most the listed clock.

| Frame before growth | First landing outside | Clock | Side added | Split of 512 moves |
| --- | --- | ---: | --- | ---: |
| 144 × 144 | (16, 72) | 1,237,136 | North | 144 + 368 |
| 144 × 160 | (72, 15) | 1,696,591 | East | 335 + 177 |
| 160 × 160 | (−73, −18) | 1,866,961 | West | 209 + 303 |
| 176 × 160 | (16, 88) | 2,062,568 | North | 232 + 280 |

For the second exit the ant takes [335 moves](Mega2/Block1696591.lean) from checkpoint 1,696,256 to the landing. After the [transfer](Continue/Bridge.lean) it takes [177 more](Mega2/Block1703936.lean) to reach checkpoint 1,696,768. Adding tiles on the east changes the row width and hence the addresses of stored tiles. Lean rejects the unchanged board trie for both horizontal extensions. Both north extensions preserve the addresses and accept the old trie. The transfer theorem checks all phases, the head and the heading in every case.

The [generation plan](generate_mega2.py) retains the [512-move cadence](SPACING.md). Four exits split four of the 64 regular blocks of 16,384 moves. The 68 resulting proof modules each import only [shared data](Mega2/Shared.lean). Together they certify 2,044 intervals of 512 moves and the eight shorter intervals in the table.

## Where can the endpoint fit?

The [nonzero cells](Mega2.lean#L31-L65) have exact bounding rectangle **[−76, 81) × [−72, 91)**. Four nonzero phases witness its extremes. Inside the compact encoding, Lean checks three empty columns on the east and thirteen empty rows on the north, covering 2,569 cells outside this rectangle without double counting. The decoder is zero beyond its frame. These bounds describe phases after the last move. A cell visited earlier may have reset to zero.

| Requirement | Least dimensions | Proof |
| --- | ---: | --- |
| Cover the nonzero cells | 157 × 163 | [Exact support and minimum size](Mega2.lean#L43-L81) |
| Use whole 16 × 16 tiles with a freely chosen origin | 160 × 176 | [Minimum tiled size](Mega2.lean#L83-L88) and [compact encoding](Mega2/Compact.lean) |
| Pad the previous 144 × 144 frame with whole tiles | 176 × 176 | [One column each side and two rows above](Mega2.lean#L91-L100) and the aligned endpoint |

[All placements](Mega2.lean#L104-L125) of a 160 × 176 rectangle covering the support have west coordinate **−79 through −76** and south coordinate **−85 through −72**, inclusive. Every such pair works. Only four of those 56 rectangles lie inside the aligned replay frame [−88, 88) × [−72, 104), since containment fixes the south coordinate to −72. This is a statement about geometry. The [repacking proof](Octa/Repack.lean) verifies one actual compact snapshot at origin (−76, −72), reducing the available tile positions from 121 to 110 while preserving the complete state.

## Reuse and verification

From `studies/atlas-cohort`, build `lake build Mega2`. A consumer can use the aligned or compact endpoint for subsequent work.

```lean
import Mega2
open AtlasFrontier.Mega2
open AtlasFrontier.Mega2.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check tight_endpoint
#check compact_origins
```

For the aligned continuation alone, build and import `Mega2.LLRRRRLRRLRLRLRR`. For the full [verifier](verify_mega2.py), run from the repository root

```sh
python3 -B studies/atlas-cohort/verify_mega2.py
```

The verifier regenerates the sources in memory, rejects 15 malformed plans, checks isolation of the last proof block and audits 2,177 named declarations. [Lean tests](Mega2.lean#L129-L169) cover wrong split lengths, invalid frame changes, stale and missing tiles, incorrect poses and failed repacking. Add `--fresh` to replay the complete import closure in an empty kernel environment.

A separate simulation rotates a direction vector and stores unreduced visit counts from blank. It compares 2,058 complete snapshots at 2,053 times, including the imported handoff, both representations at all four exits and the compact endpoint. It counts **19,803 distinct departure sites** and **18,605 nonzero cells**. These two counts come from the simulation.

The 2,056 new aligned snapshots occupy 162,875 nonempty tile slots in total. They use 10,023 new tile literals and 59 inherited tile values. Sharing takes 7,860,210 bytes of data expressions, 81.51% less than the 42,505,628 bytes of independent literals. These source sizes exclude the imported handoff, the compact endpoint, declaration headers and proof text.
