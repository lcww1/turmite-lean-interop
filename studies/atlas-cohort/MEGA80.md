# The long control at 83,886,080 moves

[Continuation](Mega80/LLRRRRLRRLRLRLRR.lean) · [Endpoint and bridge](Mega80.lean) · [Schedule](Control80.lean) · [Previous endpoint](MEGA72.md)

Lean verifies **83,886,080 moves from blank** for `LLRRRRLRRLRLRLRR`, adding 8,388,608 moves to the previous prefix.

## What remains

The proposed entrance at 102,375,435 lies 18,489,355 moves beyond this endpoint. The [terminal certificate](Mega56Handoff.lean) already proves the final 8,203 moves and all 408 symbol comparisons from a supplied snapshot at 102,367,232. **The missing bridge is 18,481,152 moves**, exactly 1,128 blocks of 16,384. Classification from blank remains conditional on this bridge.

[`progress_bridge`](Mega80.lean) puts the new continuation in the same 595 × 557 frame as the terminal test. `bridge_iff` removes the new 8,388,608 moves from the previous obligation. `combined_bridge_iff` removes 25,165,824 moves from the [original obligation](MEGA56.md). Both equivalences apply to every target snapshot and remaining duration.

## An exit after eleven moves

Each old frame covers every departure before the stated clock. The landing at that clock is outside the frame, so the next departure requires the added strip.

| Old frame | First outside position | Clock | Added side | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 560 × 528 | (248, 103) | 75,583,499 | East | 11 + 1,013 |
| 576 × 528 | (−52, 264) | 76,135,608 | North | 184 + 840 |

The eastern exit gives a second example of the 8,203-move split used in the terminal test. Starting at 75,575,296, eight full intervals and eleven more moves reach the first outside position. [`Partial.piece`](Mega80.lean) certifies these 8,203 moves. `Partial.rejoin` checks that reindexing the tiles leaves the decoded state unchanged. `Partial.rejoined_prefix` then completes the remaining 1,013 moves in the enlarged frame.

## The endpoint

The ant is at **(−130, −206) facing south** with **218,931 nonzero cells**. A separate numerical replay counts 234,360 distinct departure sites. The support spans [−301, 249] × [−262, 272]. The smallest logical rectangle is 551 × 535, and the symbol 15 at (−57, −260) requires four bits.

A minimum whole-tile frame is 560 × 544. Its west origin can range from −310 to −301 and its south origin from −271 to −262. Of these 100 placements, ten fit inside the replay frame, all with south origin −264. The [compact representation](Mega80/Compact.lean) chooses (−301, −264) and saves 34 tiles.

## Reproduction

From `studies/atlas-cohort`, run the following commands.

```bash
LEAN_NUM_THREADS=2 python3 -B verify_mega80.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega80
LEAN_NUM_THREADS=2 python3 -B verify_control80.py
lake env lean --run Schedule80Export.lean
```

The [verifier](verify_mega80.py) regenerates the [continuation](generate_mega80.py), rejects 21 malformed plans and compares 8,268 snapshots at 8,265 clocks against an independent walk using unreduced visit counts. The 8,264 direct intervals form 514 blocks. All comparisons matched. We replayed the 517 generated modules, the root proof and the schedule against built imports, checking the blocks in batches. Use `--fresh` on the verifier for a full dependency replay.

The [schedule](Control80.lean) preserves all saved prefixes except index 238. Across the 866 rows the total is 112,585,263 moves, with 1,675,211,619,350 remaining to the survey clocks.
