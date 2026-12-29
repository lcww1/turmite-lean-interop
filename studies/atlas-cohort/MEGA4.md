# From blank to 4,194,304 moves

[Lean continuation](Mega4/LLRRRRLRRLRLRLRR.lean) · [Endpoint proofs](Mega4.lean) · [Earlier 2,097,152 moves](MEGA2.md) · [Four priorities](PROGRESS.md)

After **4,194,304 moves** from blank, `LLRRRRLRRLRLRLRR` is at **(68, −48), facing south**. Lean identifies the complete tape and proves it has **29,966 nonzero cells**. The [continuation](Mega4/LLRRRRLRRLRLRLRR.lean#L145-L149) reuses the endpoint of `Mega2`, adding 2,097,152 moves for the same spelling. The proposed entrance at move 102,375,435 still needs **98,181,131 moves** and an entrance check.

## Five changes of frame

Each move writes the departure cell. A segment can end with the head outside the frame. For each of the five frames below, [`exact_horizons`](Mega4.lean#L67-L75) proves that all writes of the first *n* moves from blank fit exactly when *n* is at most the clock shown.

| Frame before growth | First landing outside | Clock | Side added | Split of 512 moves |
| --- | --- | ---: | --- | ---: |
| 176 × 176 | (−9, −73) | 2,207,818 | South | 74 + 438 |
| 176 × 192 | (−89, −18) | 2,515,517 | West | 61 + 451 |
| 192 × 192 | (88, 17) | 2,686,879 | East | 415 + 97 |
| 208 × 192 | (8, 104) | 3,438,112 | North | 32 + 480 |
| 208 × 208 | (−17, −89) | 3,492,374 | South | 22 + 490 |

For example, the final split runs [22 moves](Mega4/Block3492374.lean) from checkpoint 3,492,352 to the landing. The [padding proof](Continue/Bridge.lean) checks the new blank row of 16 × 16 tiles below the old board and the new address of each old tile. The next [490 moves](Mega4/Block3506176.lean) reach 3,492,864. Only the north extension leaves all tile addresses unchanged. The [tests](Mega4.lean#L181-L224) exercise each boundary, incorrect split lengths, failed transfers, stale and missing tile values, incorrect poses and failed repacking.

The [generation plan](generate_mega4.py) retains 512 moves per regular checkpoint interval and 16,384 moves per regular proof block. Five crossings split five blocks, giving 133 independently importable proof blocks covering 4,091 intervals of 512 moves plus the ten shorter intervals in the table. Each block imports only [shared data](Mega4/Shared.lean). The [assembly](Mega4/LLRRRRLRRLRLRLRR.lean) supplies their starting states from the verified blank walk.

## Size of the final tape

The nonzero phases have bounding rectangle **[−104, 97) × [−92, 113)**. Lean proves [four nonzero phases at the extremes](Mega4.lean#L89-L94). The compact encoding contains seven empty columns on the east and three empty rows on the north, totalling 2,059 empty cells outside those bounds. The decoder is zero beyond its frame.

| Requirement | Least dimensions | Proof |
| --- | ---: | --- |
| Cover the nonzero phases | 201 × 205 | [Exact support bounds](Mega4.lean#L96-L134) |
| Use whole 16 × 16 tiles with freely chosen origin | 208 × 208 | [Minimum tiled size](Mega4.lean#L136-L141) and [compact encoding](Mega4/Compact.lean) |
| Pad the preceding 176 × 176 frame with whole tiles | 208 × 224 | [Minimum padding](Mega4.lean#L144-L154) and [aligned endpoint](Mega4/LLRRRRLRRLRLRLRR.lean#L256-L257) |

A 208 × 208 frame covers this support exactly when its west edge lies between −111 and −104 and its south edge lies between −95 and −92, inclusive. Of those 32 placements, [four fit](Mega4.lean#L157-L165) inside the replay frame, with the west edge fixed at −104. The actual [repacking proof](Mega4/Compact.lean) uses origin (−104, −92), reducing the available tile positions from 182 to 169.

The [support enumeration](Mega4.lean#L7-L56) works for any decoded sparse snapshot. It lists coordinates with nonzero phase in row-major order and proves membership in both directions, absence of duplicates and a row-wise counting formula. Applying it to the smaller encoding gives [`support_count`](Mega4.lean#L170-L177), an exact cardinality result for the infinite tape. A separate simulation counted **31,895 distinct departure sites**. A site whose phase has cycled to zero belongs to the visit history but contributes nothing to the support.

## Reuse and verification

In `studies/atlas-cohort` run `lake build Mega4`, then use

```lean
import Mega4
open AtlasFrontier.Mega4
open AtlasFrontier.Mega4.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check tight_endpoint
#check compact_origins
#check support_count
#check AtlasFrontier.SnapshotCells.mem
```

For the aligned continuation alone, build and import `Mega4.LLRRRRLRRLRLRLRR`. To run the [verifier](verify_mega4.py), use the following command from the repository root.

```sh
python3 -B studies/atlas-cohort/verify_mega4.py
```

The verifier checks the generated sources, rejects 15 malformed plans, tests isolation of the final proof block and audits 4,299 named declarations. The generator replays the continuation on demand when scanning the checkpoints in separate passes, avoiding thousands of simultaneous copies of the tape. An independent simulation from blank rotates a direction vector and uses unreduced visit counts. It compares 4,108 complete snapshots at 4,102 distinct times, including the imported handoff, both encodings at each crossing and the compact endpoint. Add `--fresh` for a kernel replay of the full import closure.

The 4,106 new aligned snapshots occupy 513,626 nonempty tile slots in total. They use 20,045 new tile literals and 93 inherited tile values. Shared data expressions take 22,387,424 bytes, an 83.36% reduction relative to 134,559,291 bytes of independent literals. The comparison excludes the imported handoff, compact endpoint, declaration headers and proof text. It measures source storage only. See the [separate module experiment](MODULES.md) for the cost of compiling and importing shared values.
