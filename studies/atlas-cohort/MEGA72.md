# The long control at 75,497,472 moves

[Continuation](Mega72/LLRRRRLRRLRLRLRR.lean) · [Endpoint and bridge](Mega72.lean) · [Schedule](Control72.lean) · [Previous endpoint](MEGA64.md)

Lean verifies **75,497,472 moves from blank** for `LLRRRRLRRLRLRLRR`. This extends the previous prefix by 8,388,608 moves and reduces the missing bridge to **26,869,760 moves**.

## What remains before the entrance

| Physical clocks | Evidence |
| --- | --- |
| 0 to 67,108,864 | [Previous prefix from blank](MEGA64.md) |
| 67,108,864 to 75,497,472 | Verified continuation |
| 75,497,472 to 102,367,232 | Open bridge of 26,869,760 moves |
| 102,367,232 to 102,375,435 | [Verified tail](Mega56Handoff.lean) from a supplied state |

**Classification from blank at 102,375,435 remains conditional.** The survey clock is 26,877,963 moves beyond the new endpoint. The final 8,203 moves already have a proof from the terminal snapshot, including 408 symbol comparisons at 222 distinct sites. The missing segment ends at that snapshot and spans exactly **1,640 blocks of 16,384 moves**.

The [bridge theorems](Mega72.lean) use the same 595 × 557 frame as the terminal test. `progress_bridge` certifies the extension inside that frame. `bridge_iff` removes those 8,388,608 moves from the previous obligation, and `combined_bridge_iff` removes 16,777,216 moves from the [original obligation](MEGA56.md). Both equivalences hold for every target snapshot and residual length. The [cancellation lemma](../../TurmiteInterop/ReplayCut.lean) uses equality of decoded states, so the intermediate snapshots can use different encodings of the same tape.

## Where the frame changes

Each row gives the first landing outside the indicated frame. A segment may end at that landing. The next departure needs the enlarged frame.

| Old frame | First outside position | Clock | Added side | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 544 × 496 | (−71, −249) | 68,950,474 | South | 458 + 566 |
| 544 × 512 | (−14, 248) | 69,948,928 | North | 512 + 512 |
| 544 × 528 | (−297, −20) | 74,379,017 | West | 777 + 247 |

At the northern exit the same tile keys still work. The other two expansions require reindexing. `Tests.reject_transfers` checks all three cases.

## A unique compact placement inside the replay frame

The endpoint is **(8, 86) facing north**, with **204,025 nonzero cells**. An independent numerical replay counts 218,042 distinct departure sites. Sites restored to phase zero are absent from the nonzero support.

The support spans **[−299, 244] × [−252, 262]**. The phase 15 at (−67, −249) forces at least four bits per cell in the replay encoding.

| Encoding | Minimum dimensions | Origins |
| --- | --- | --- |
| Inherited tile lattice | 560 × 528 | (−312, −264) |
| Whole tiles, shifted lattice | 544 × 528 | (−299, *y*) for −265 ≤ *y* ≤ −252 |
| Partial edge tiles allowed | 544 × 515 | (−299, −252) |

The support uses the full width of a minimum whole-tile frame, fixing its west edge. The replay frame and compact frame have the same height, so containment also fixes the south edge. Of the 14 optimal whole-tile placements, only **(−299, −264)** lies inside the replay frame. `unique_nested` identifies this placement with the [compact snapshot](Mega72/Compact.lean), saving 33 tiles. The previous endpoint admitted nine such placements.

## Reproduction

The [generator](generate_mega72.py) applies the [existing spacing policy](MEGA48.md#checkpoint-spacing) to 8,192 nominal intervals. It leaves 8,158 intact, halves 19, quarters 12 and splits three at exact exits. This yields **8,250 direct intervals in 515 blocks**. The 8,253 new replay snapshots share 59,490 new tile literals and 849 inherited values. Data expressions occupy 272,589,296 bytes versus 1,990,629,632 bytes for independent literals.

Run these commands from `studies/atlas-cohort`.

```bash
LEAN_NUM_THREADS=2 python3 -B verify_mega72.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega72
LEAN_NUM_THREADS=2 python3 -B verify_control72.py
lake env lean --run Schedule72Export.lean
```

The [verifier](verify_mega72.py) regenerates the sources, rejects 21 malformed plans, audits imports and axioms, and compares 8,255 snapshots at 8,251 clocks with a separate walk using unreduced visit counts. The comparisons include the inherited starting state, both encodings at each exit and the compact endpoint. All 8,255 comparisons matched. We replayed the 518 generated modules, the root proof and the schedule with the Lean kernel against built imports, using batches for the 515 blocks. Add `--fresh` to the verifier to replay the entire dependency closure.

The [schedule](Control72.lean) replaces only zero-based index 238. `unchanged` preserves the full saved prefix at every other index. `bridge_length` connects the step increase to the remaining bridge and terminal tail. Across 866 rows the total reaches 104,196,655 moves, leaving 1,675,220,007,958 moves to the respective survey clocks.
