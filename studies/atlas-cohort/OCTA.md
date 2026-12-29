# A verified blank walk to move 524,288

[Lean control](Octa/LLRRRRLRRLRLRLRR.lean) · [Bounds and tests](Octa.lean) · [Earlier control](QUAD.md) · [Four priorities](PROGRESS.md)

For `LLRRRRLRRLRLRLRR`, Lean proves that the head reaches **(10, 18), facing south**, after 524,288 moves from blank. The endpoint theorem identifies every phase on the infinite lattice. The proof reuses the previous 262,144 moves. The proposed entrance is at move 102,375,435. The theorem `resume` leaves **101,851,147 moves** from this endpoint. This spelling contributes just one prefix to the schedule.

## Four first exits

A move writes its departure cell and then lands. The first landing outside a rectangle is legal. Before the next move the proof must account for the new departure site. The [exact horizons](Octa.lean) give the largest number of moves from blank whose writes fit each of four successive rectangles. At each limit the proof adds one row or column of 16 × 16 tiles.

| Frame before growth | First landing outside | Time | Side added | Split of the 256 moves |
| --- | --- | ---: | --- | ---: |
| 80 × 96 | (−41, 10) | 287,741 | West | 253 + 3 |
| 96 × 96 | (40, 9) | 355,199 | East | 127 + 129 |
| 112 × 96 | (−22, 56) | 401,040 | North | 144 + 112 |
| 112 × 112 | (−1, −41) | 451,510 | South | 182 + 74 |

For example, the [first part](Octa/Block287741.lean) stops three moves short of the next regular checkpoint. The [continuation](Octa/Block294912.lean) starts with those three moves. The [padding theorem](Continue/Bridge.lean) checks the entire transported snapshot and preserves the write bound on the earlier walk. Only the northern extension keeps the tile addresses unchanged. Supplying the unmodified trie fails the transfer check at each of the other three crossings.

## Two different minima for the same state

Four extreme cells of the endpoint have nonzero phases at (−50, 5), (45, 16), (−6, −46) and (−18, 60). Consequently any frame encoding the full endpoint must span at least 96 columns and 107 rows.

* **Preserving the existing alignment.** When extending the original 80 × 96 rectangle by whole tiles, all four margins must grow. The final replay frame, [−56, 56) × [−56, 72), has the minimum possible width and height under this restriction. It has 56 tile positions.
* **Allowing a different origin.** A whole-tile frame must have dimensions at least 96 × 112. The [compact snapshot](Octa/Compact.lean) attains both bounds on [−50, 46) × [−46, 66), with 42 tile positions. The [repacking theorem](Octa/Repack.lean) certifies identical pose and phases when a smaller frame lies inside a larger one. It compares every cell of the larger rectangle. Both decoders read zero everywhere else.

The compact encoding reduces the number of tile positions by 25%. This is a statement about the endpoint geometry. It gives neither a 25% proof-size reduction nor a write bound for the earlier walk in the compact frame.

## Reproduction

From the repository root run

```sh
python3 -B studies/atlas-cohort/verify_octa.py --fresh
```

The [generator](generate_octa.py) emits 36 independently importable proof blocks. Each imports only [shared data](Octa/Shared.lean). Four of the 32 regular 8,192-move blocks split at the exits. The 1,028 direct replay intervals comprise 1,020 intervals of length 256 and eight pieces at the crossings.

Across 1,032 new snapshots, including both representations at each crossing, there are 37,669 occupied tile slots. Sharing supplies 3,540 distinct new literals and 24 inherited values. The data expressions occupy 2,058,152 UTF-8 bytes versus 9,493,378 for separately expanded expressions, a 78.3% reduction. These counts exclude the imported handoff, optional compact encoding, declaration headers and proofs.

The [verifier](verify_octa.py) regenerates the inputs, checks the final block in isolation and audits 1,118 declarations. A separate walk from blank rotates a direction vector and stores unreduced visit counts. It compares 1,034 complete snapshots at 1,029 times, including the imported handoff, both encodings at every transfer and the compact final state. It finds 7,680 distinct departure sites and 7,202 nonzero cells at the end. [Negative tests](Octa.lean) exercise frame limits, transfers, split lengths, stale or missing tiles, pose changes and invalid repacking. The optional `--fresh` flag replays the full import closure through the kernel.
