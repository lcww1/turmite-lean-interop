# Two verified stretches of the long control

[From blank](Mega56/LLRRRRLRRLRLRLRR.lean) · [Endpoint and bridge](Mega56.lean) · [Terminal comparison](Mega56Handoff.lean) · [Previous endpoint](MEGA48.md)

Lean verifies **58,720,256 moves from blank** for `LLRRRRLRRLRLRLRR`. The ant is at **(38, 66) facing north**, with **171,328 nonzero cells**. Separately, a 9,216-move replay from a supplied late state passes the actual Atlas entrance test after 8,203 moves. The remaining gap is **43,646,976 moves**.

| Physical clocks | Status |
| --- | --- |
| 0 through 58,720,256 | Verified from blank |
| 58,720,256 to 102,367,232 | Open in Lean |
| 102,367,232 to 102,375,435 | Verified from the supplied state, including all entrance observations |
| 102,375,435 to 102,376,448 | The remaining 1,013 moves of the ninth block are also verified |

The clock labels on the late states come from numerical simulation. The from-blank classification at the proposed entrance is **conditional**. This work adds no solved Atlas row.

## The entrance test on the actual control

[`Mega56Handoff`](Mega56Handoff.lean) imports the [existing record](Frontier256/Starts19.lean), [write window](Frontier256/Bounds.lean) and [reusable entrance comparison](Mega48Handoff.lean). It can be checked independently of the long prefix. A [generator](generate_mega56_handoff.py) supplies ten proposed snapshots. Lean checks nine consecutive 1,024-move segments, then cuts the ninth after eleven moves. The snapshot at the proposed entrance is computed inside Lean.

* `queries` checks **408 comparisons at 222 distinct sites**. `cutoff` certifies that the finite list suffices under the write bound.
* `match_all` establishes the required position (−302, −183), westward heading and every symbol equality. `complete` combines that comparison with the departure bound over all 8,203 moves.
* `neighbors` rejects the preceding and following clocks. `marks` rejects erasing (−303, −189) and accepts erasing the origin, where the tape changes outside the tested sites. These checks make no assertion of earliest entrance.

[The main theorem](Mega56.lean) `AtlasFrontier.Mega56.classified_if_bridge` takes **one remaining segment**. Its initial snapshot `widened` represents the verified endpoint in the 595 × 557 entrance window. Its final snapshot is `Mega56Handoff.at102367232`. The segment must prove exact decoded state equality at the join and bound the intervening departures. The conclusion is the recorded flexible classification at clock 102,375,435 with lag 208 and minimum visit count one.

The [independent C++ replay](verify_mega56_handoff.py) runs from blank separately to each of three clocks and checks the **entire** resulting trie and pose in Lean. It matches both ends of the late replay and the internal cut. The cut also matches the [stored rectangle digest](frontier256-replay.csv). This numerical check supplies no proof of the gap.

## Four exact exits and a smaller endpoint

The old frame covers precisely the first *n* departures for *n* at most the listed clock. A landing outside the frame is permitted. The next departure needs the added strip.

| Frame | First outside position | Clock | Added side | Split of 1,024 moves |
| --- | --- | ---: | --- | ---: |
| 480 × 464 | (216, −39) | 52,291,443 | East | 883 + 141 |
| 496 × 464 | (−265, −60) | 54,368,293 | West | 37 + 987 |
| 512 × 464 | (−36, 232) | 56,552,920 | North | 472 + 552 |
| 512 × 480 | (127, −233) | 58,203,194 | South | 58 + 966 |

The endpoint support spans **[−272, 220] × [−233, 235]**. Lean proves each edge necessary, the four-bit lower bound and the exact number of nonzero cells. The independent numerical walk records 183,278 distinct departure sites, including sites whose phase has returned to zero.

| Encoding | Minimum size | Possible origins |
| --- | --- | --- |
| Inherited tile lattice | 512 × 496 | (−280, −248) |
| Whole tiles, shifted lattice | 496 × 480 | 48, all inside the replay frame |
| Partial edge tiles allowed | 493 × 469 | (−272, −233) |

The [compact snapshot](Mega56/Compact.lean) uses (−272, −233), saving 62 tiles. The optimal whole-tile origins are exactly −275 through −272 horizontally and −244 through −233 vertically. The unique minimum logical frame contains 231,217 cells.

## Replay and verification

The [previous spacing policy](MEGA48.md#checkpoint-spacing) split 33 intervals into halves and 16 into quarters among 8,192 nominal intervals. Four more intervals split at exact exits and 8,139 remained intact. This gives **8,277 direct proofs in 516 independent blocks**. The 8,281 new replay snapshots share 59,416 new tile literals and 695 inherited values across 6,149,267 occupied tile slots. Their data expressions occupy 228,296,458 bytes, compared with 1,659,440,340 bytes when repeated in full.

From `studies/atlas-cohort`, the first command checks the terminal rehearsal and replays its import closure. The second adds the independent numerical comparison with C++17.

```bash
python3 -B verify_mega56.py --handoff-only --fresh
python3 -B verify_mega56_handoff.py
```

The [full verifier](verify_mega56.py) regenerates the [continuation](generate_mega56.py), rejects 21 malformed schedules, checks imports and axioms, and compares 8,283 snapshots at 8,278 times with an independent walk using unreduced visit counts. This includes the inherited state, both representations at each exit and the compact endpoint.

```bash
LEAN_NUM_THREADS=2 python3 -B verify_mega56.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega56 Mega56Handoff
```

For the long proof we replayed the new modules against their built dependencies, in batches. Add `--fresh` to the full verifier to replay the complete import closure as well.
