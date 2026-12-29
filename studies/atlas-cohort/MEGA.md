# A verified walk from blank to move 1,048,576

[Lean proof](Mega/LLRRRRLRRLRLRLRR.lean) · [Support bounds and tests](Mega.lean) · [Previous control](OCTA.md) · [Checkpoint spacings](SPACING.md) · [Four priorities](PROGRESS.md)

For `LLRRRRLRRLRLRLRR` Lean proves that the head reaches **(22, −38), facing north**, at move **1,048,576** from blank. The endpoint theorem also identifies the phase at every cell of the infinite lattice. The [earlier proof](OCTA.md) supplies the first 524,288 moves. The schedule counts this spelling once, with its longer prefix. The proposed entrance at move 102,375,435 still requires the remaining **101,326,859 moves** and an entrance check.

## Three exact first exits

The extension saves the board every 512 moves and at each first landing outside the current frame. The departure site must be inside when a move writes, so the landing is valid while one further move would fail. The [horizon theorem](Mega.lean#L15-L20) gives an equivalence for every length *n*. The writes of the first *n* moves from blank fit a listed frame exactly when *n* is at most the indicated clock.

| Frame before growth | First landing outside | Clock | Side added | Split of the 512 moves |
| --- | --- | ---: | --- | ---: |
| 112 × 128 | (−57, −12) | 778,501 | West | 261 + 251 |
| 128 × 128 | (56, 25) | 806,463 | East | 63 + 449 |
| 144 × 128 | (−5, −57) | 1,046,450 | South | 434 + 78 |

For example, the second crossing occurs [63 moves](Mega/Block806463.lean) after the checkpoint at move 806,400. Transport adds a column of tiles on the east. The new row width changes the addresses of existing tiles. The [padding proof](Continue/Bridge.lean) compares the complete board across the change, transports the earlier bound on writes and allows the [next 449 moves](Mega/Block819200.lean) to reach the usual checkpoint at 806,912. All three transfers reject the original trie when supplied unchanged.

The [generation plan](generate_mega.py) uses 32 regular blocks of 16,384 moves. The three exits each split one block, producing 35 independent proof modules. They import only [shared data](Mega/Shared.lean). There are 1,027 direct intervals, of which 1,021 have length 512 and the other six are the pieces in the table. This use of the [earlier spacing comparison](SPACING.md) does not by itself measure the cost of other spacings on this walk.

Across 1,030 new snapshots the board tries have 55,734 occupied tile slots. Their 5,026 distinct nonzero values use 4,984 new literals and 42 values inherited from the previous endpoint. The shared data expressions occupy 3,009,427 bytes, 78.81% less than the 14,199,319 bytes needed to expand each one independently. This comparison includes both representations of each crossing and excludes the imported handoff, the optional compact endpoint, declaration headers and proof text.

## What has to fit at the endpoint?

The final aligned replay frame covers [−72, 72) × [−72, 72). The minimum dimensions depend on which of three constraints the frame must meet.

| Constraint | Minimum dimensions | Evidence |
| --- | ---: | --- |
| Cover every nonzero cell | 123 × 129 | [Exact support bounds](Mega.lean#L64-L88) |
| Encode the endpoint with whole tiles and a freely chosen origin | 128 × 144 | [Repacked state](Mega/Compact.lean) and [lower bound](Mega.lean#L107-L112) |
| Add whole tile rows and columns to the 524,288-move frame | 144 × 144 | [Necessary margins](Mega.lean#L116-L125) and the final replay frame |

The exact bounding rectangle is **[−62, 61) × [−58, 71)**. Four phase-one cells witness the extreme coordinates. The compact encoding covers [−62, 66) × [−72, 72), and [three disjoint strips](Mega.lean#L48-L53) account for all 2,565 cells of that encoding outside the bounding rectangle. Lean proves they are zero and uses the decoder’s zero value outside the frame. The theorem applies to any proposed rectangle. It concerns the endpoint only. A cell that reset to zero may have been visited earlier.

Changing alignment reduces the frame from 81 to 72 tile positions. [Repacking](Octa/Repack.lean) proves that both encodings denote exactly the same state. This permits continuation from the compact endpoint. The replay bound on earlier writes still uses the successively padded frames.

## Reproduction

From the repository root run

```sh
python3 -B studies/atlas-cohort/verify_mega.py --fresh
```

The [verifier](verify_mega.py) regenerates the proof sources and tests 13 malformed plans. It also checks that the final proof block imports no earlier proof blocks, audits 1,113 named theorems and compares every complete snapshot with a separate simulation that rotates a direction vector and stores unreduced visit counts. The simulation uses 1,028 times and 1,032 snapshots, including the imported handoff, both encodings at each exit and the compact final encoding. It records 11,963 distinct departure sites and 11,221 nonzero cells at the endpoint. Lean [negative tests](Mega.lean#L129-L163) exercise stale and missing tile values, pose errors, changes of frame, invalid repacking and incorrect split lengths.

Omit `--fresh` to skip replaying the complete import closure in an empty kernel environment. For the continuation theorem alone, build `Mega.LLRRRRLRRLRLRLRR` from `studies/atlas-cohort`. Import `Mega` for the bounds, compact endpoint and negative tests.
