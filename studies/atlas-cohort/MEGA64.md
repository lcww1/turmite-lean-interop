# A shorter bridge for the long control

[Replay](Mega64/LLRRRRLRRLRLRLRR.lean) · [Endpoint and bridge](Mega64.lean) · [Schedule](Control64.lean) · [Previous endpoint](MEGA56.md)

Lean verifies **67,108,864 moves from blank** for `LLRRRRLRRLRLRLRR`. The final pose is **(−160, 52) facing north** with **190,027 nonzero cells**. An independent numerical replay counts 203,343 distinct departure sites. A site can return to phase zero after 16 visits, so the two counts measure different things.

| Physical clocks | Role |
| --- | --- |
| 0 to 58,720,256 | Previous prefix from blank |
| 58,720,256 to 67,108,864 | Verified 8,388,608-move continuation |
| 67,108,864 to 102,367,232 | Remaining bridge of 35,258,368 moves |
| 102,367,232 to 102,375,435 | Verified 8,203-move tail from a supplied state |

## What the bridge would prove

The [terminal test](Mega56Handoff.lean) already checks 408 comparisons at 222 distinct sites. Its initial snapshot carries the simulation clock 102,367,232. Connecting this state to blank is still necessary for this argument.

The [new endpoint proof](Mega64.lean) places the compact endpoint in the same 595 × 557 window as the test. `progress_bridge` transports the 8,388,608 new moves into that window. `bridge_iff` cancels precisely this prefix for **any** final snapshot and remaining duration. The two bridge obligations are equivalent even if the same tape has different trie representations. The argument uses [`ReplayCut.suffix`](../../TurmiteInterop/ReplayCut.lean) and segment composition.

For the terminal snapshot, the old obligation covers 43,646,976 moves. The shortened obligation covers 2,152 blocks of 16,384 moves. `classified_if_bridge` takes that segment as a premise. **Classification from blank at 102,375,435 remains conditional.** The last 8,203 moves are already covered by the terminal test.

## Frame exits and endpoint

A segment of length *n* requires exactly the first *n* departures to stay inside its frame. The initial landing outside is allowed. Each split below is at such a landing, before the next departure.

| Old frame | First outside position | Clock | Added side | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 512 × 496 | (−281, −64) | 62,973,989 | West | 37 + 987 |
| 528 × 496 | (232, 95) | 66,004,867 | East | 899 + 125 |

The final nonzero support spans **[−285, 234] × [−247, 243]**. The symbol at (−73, −244) is 15, so the tape needs at least four bits per cell in the replay encoding.

| Encoding | Minimum size | Possible origins |
| --- | --- | --- |
| Inherited tile lattice | 544 × 496 | (−296, −248) |
| Whole tiles, shifted lattice | 528 × 496 | 54 in total, nine nested inside the replay frame |
| Partial edge tiles allowed | 520 × 491 | (−285, −247) |

The [compact snapshot](Mega64/Compact.lean) uses (−285, −248) and saves 31 whole tiles. The 54 possible origins have west coordinate −293 through −285 and south coordinate −252 through −247. A nested frame must keep its south coordinate at −248 because both frames have height 496. [At the previous endpoint](MEGA56.md), every minimum whole-tile placement was nested.

## Reproduction

The [checkpoint policy](MEGA48.md#checkpoint-spacing) leaves 8,152 nominal intervals intact, halves 24, quarters 14 and splits two at frame exits. This gives **8,260 direct intervals in 514 blocks**. The [generator](generate_mega64.py) shares 59,137 new tile literals and 777 inherited values across 8,262 new replay snapshots. Data expressions occupy 250,939,581 bytes, compared with 1,837,583,387 bytes for independent literals. This comparison concerns source expressions only.

From `studies/atlas-cohort`, run the following commands.

```bash
LEAN_NUM_THREADS=2 python3 -B verify_mega64.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega64
LEAN_NUM_THREADS=2 python3 -B verify_control64.py
lake env lean --run Schedule64Export.lean
```

The [verifier](verify_mega64.py) regenerates the sources in memory, rejects 21 malformed plans, audits imports and axioms, and compares 8,264 snapshots at 8,261 clocks against a separate walk using unreduced visit counts. These comparisons include the inherited starting state, both encodings at each exit, and the compact endpoint. We checked all 517 generated modules and the root with the Lean kernel against built imports, using batches for the 514 blocks. All snapshot comparisons matched. The kernel command above checks the same modules in one invocation. Add `--fresh` to the verifier for a full dependency replay. For the terminal test alone, use `python3 -B verify_mega64.py --handoff-only --fresh` and `python3 -B verify_mega56_handoff.py`.

The [schedule](Control64.lean) replaces only index 238 of 866 prefixes and preserves all row and window assignments. Its total is 95,808,047 moves, with 1,675,228,396,566 remaining to the respective survey clocks.
