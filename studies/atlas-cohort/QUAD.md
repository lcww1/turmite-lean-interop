# A verified blank walk to move 262,144

[Lean proof](Quad/LLRRRRLRRLRLRLRR.lean) · [Frame bounds and tests](Quad.lean) · [Earlier control](INTERVALS.md#the-131072-move-control) · [Progress](PROGRESS.md)

For `LLRRRRLRRLRLRLRR`, Lean proves that after 262,144 moves from blank the ant is at (−14, 0) facing north. The endpoint theorem identifies the entire infinite tape with the decoded [saved state](Quad/Shared.lean). The proposed entrance is at move 102,375,435. The theorem `resume` leaves **102,113,291 moves** from the new endpoint. The longer prefix replaces the earlier entry for this spelling.

## Where the old frame stops working

The proof reuses the previous 131,072 moves and the same 80 × 80 frame. The first landing outside [−40, 40)² is **(−10, 40) at move 191,616**. Lean proves that every earlier departure was inside the frame. A move writes its departure cell, so this landing is legal. [`exact_horizon`](Quad.lean) proves that the old frame covers all writes of a blank prefix exactly when its length is at most 191,616.

| From | To | Moves | Frame |
| ---: | ---: | ---: | --- |
| 131,072 | 191,616 | 60,544 | Original 80 × 80 |
| 191,616 | 262,144 | 70,528 | 80 × 96 |

One 256-move interval straddles the crossing. We [stop after 128 moves](Quad/Block191616.lean), add a northern row of tiles, then [complete the remaining 128](Quad/Block196608.lean). Increasing the height keeps the tile addresses unchanged. The [padding proof](Continue/Bridge.lean) checks that the same packed snapshot represents the same state in both frames. In particular, every added tile is zero at the crossing.

The final tape has nonzero phases at (−39, 2), (35, 4), (−19, −33) and (−18, 48). Any rectangular frame encoding that endpoint must span at least 75 columns and 82 rows. [`minimum_tiled`](Quad.lean) proves that if both dimensions are multiples of 16, an 80 × 96 frame attains the minimum in each dimension, even allowing translations. No minimality claim is made for partial tiles.

## Verification and reproduction

The [generator](generate_quad.py) emits 17 separately importable blocks. Fifteen span 8,192 moves each and one original block splits into 3,200 and 4,992. All use direct moving replay. The 513 new states contain 12,087 occupied tile slots. Sharing uses 1,769 new literal values and 15 inherited values. Their data expressions occupy 805,159 UTF-8 bytes against 3,102,766 for individually expanded states, a 74.1% reduction. This comparison excludes the imported state, declaration headers and proofs.

From the repository root run

```sh
python3 -B studies/atlas-cohort/verify_quad.py --fresh
```

The [verifier](verify_quad.py) regenerates the inputs in memory, checks the block imports and audits 563 declarations. A separate calculation with unreduced visit counts and a rotating direction vector compares all 514 full states, including the handoff. It finds 4,588 distinct departure sites and 4,345 nonzero cells at the end. [Negative tests](Quad.lean) change the transfer, interval length, frame, tile values and final pose. The optional `--fresh` flag replays the whole import closure through the kernel.
