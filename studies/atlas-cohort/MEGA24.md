# A verified blank walk through 25,165,824 moves

[Lean continuation](Mega24/LLRRRRLRRLRLRLRR.lean) · [Endpoint and support](Mega24.lean) · [Previous endpoint](MEGA16.md) · [Four priorities](PROGRESS.md)

After **25,165,824 moves** from blank, `LLRRRRLRRLRLRLRR` is at **(−16, −24), facing north**. Lean proves the [pose](Mega24.lean#L39-L41) and counts **96,135 nonzero cells** on the infinite tape. The [continuation](Mega24/LLRRRRLRRLRLRLRR.lean#L659-L668) reuses the first 16,777,216 moves and verifies a further 8,388,608. To establish the proposed Atlas entrance at 102,375,435 we still need **77,209,611 moves** and the entrance check.

## Six sharp frame horizons

A move writes its departure cell. At the first landing outside a frame, all earlier writes fit. The next write would be outside. For each row [`exact_horizons`](Mega24.lean#L20-L32) proves that the first *n* writes fit exactly when *n* ≤ *t*.

| Old frame | First outside position | Clock *t* | Side added | Split of 512 moves |
| --- | --- | ---: | --- | ---: |
| 336 × 320 | (−27, −153) | 17,084,446 | South | 30 + 482 |
| 336 × 336 | (−185, −82) | 18,930,233 | West | 57 + 455 |
| 352 × 336 | (152, −17) | 19,879,167 | East | 255 + 257 |
| 368 × 336 | (46, 168) | 20,611,688 | North | 104 + 408 |
| 368 × 352 | (−15, −169) | 23,236,170 | South | 74 + 438 |
| 368 × 368 | (168, 99) | 24,534,847 | East | 319 + 193 |

Each extension adds a single strip of 16 × 16 tiles. [Padding](Continue/Bridge.lean) preserves the whole state. Only the northward extension keeps the old tile keys. Splitting at all six exits gives **16,378** full intervals and **12** shorter intervals. The 518 proof blocks end at multiples of 16,384 moves or at an exit.

## Three ways to store the endpoint

The [four nonzero witnesses and empty margins](Mega24.lean#L43-L79) place the support in the inclusive rectangle **[−193, 169] × [−170, 179]** and force all four bounds. The phase at the origin is 14, so the representation needs at least four bits per cell. Applying the [general encoding theorem](Balance/Encode.lean) gives a [necessary and sufficient condition](Mega24.lean#L137-L151) for any proposed sparse frame, including one with partial edge tiles.

| Constraint | Minimum width × height | Tile positions | Southwest corner |
| --- | ---: | ---: | --- |
| Keep the inherited tile lattice | 384 × 368 | 24 × 23 | (−200, −184) |
| Allow both axes to shift, keep whole tiles | 368 × 352 | 23 × 22 | 18 choices |
| Allow partial edge tiles | 363 × 350 | 23 × 22 | (−193, −170) |

The [aligned lower bound](Mega24.lean#L105-L124) holds even when the frame need only encode the final state. Every strip added during the walk is necessary on this lattice. Changing the origin saves **46 tile positions**. This measures the capacity of the frame. Sparse snapshots omit empty tiles.

A whole-tile minimum can start at any x from −198 to −193 and any y from −172 to −170. [Lean enumerates all 18 pairs](Mega24.lean#L153-L167) without duplicates and proves each pair works. All 18 frames lie inside the aligned frame. The checked [compact snapshot](Mega24/Compact.lean#L42-L51) uses (−193, −170). It shifts the origin seven cells east and fourteen north, leaving five empty columns on the east and two empty rows on the north. Lean compares the two tapes across all 23 bands of the larger frame and verifies both pose fields. With partial tiles the [unique minimum rectangle](Mega24.lean#L169-L186) covers **127,050 logical cells**. These minima concern the endpoint only.

## Counting nonzero cells

[Lean counts 22 consecutive bands](Mega24.lean#L188-L237) in the compact frame and joins the counts with [`Repack.joinCount`](Repack.lean). Its indices ensure adjacent bands meet exactly. The [support enumeration](Mega4.lean#L7-L56) covers the infinite plane without duplicates.

| Row offsets from the south | Nonzero cells per successive 16-row band |
| --- | --- |
| 0–63 | 1,592, 3,768, 4,155, 4,364 |
| 64–127 | 4,685, 4,954, 5,069, 5,008 |
| 128–191 | 4,930, 5,060, 5,191, 5,189 |
| 192–255 | 5,210, 5,103, 4,867, 4,737 |
| 256–319 | 4,688, 4,697, 4,309, 4,059 |
| 320–351 | 3,436, 1,064 |

An independent Python walk counted **102,547 distinct departure sites**. By the endpoint 6,412 of those sites had returned to phase zero. Only the nonzero count of **96,135** is proved in Lean.

## Reproduction

From `studies/atlas-cohort`, run `python3 -B verify_mega24.py`. Add `--workers 4` to allow up to four concurrent snapshot comparisons. After building, run `LEAN_NUM_THREADS=4 lake env leanchecker --verbose Mega24` to replay the 522 new modules against their built imports. Use `--fresh` on the Python command to request the entire import closure.

The [generator](generate_mega24.py) uses the [packed checkpoint code](generate_mega8.py) and [strip comparison generator](generate_mega16.py). The [verifier](verify_mega24.py) checks the previous and new generated sources, the 16,390 new interval lengths, 15 malformed plans and axiom dependencies for 17,038 named declarations. [Negative tests](Mega24.lean#L240-L296) cover narrow encodings, misplaced bounds, stale and missing tiles, incorrect splits, failed transfers and changes to the pose.

A second simulator starts from blank, rotates an integer direction vector and records unreduced visit counts in a dictionary. It maintains a separate hexadecimal encoding of changed tiles for comparison. It rebuilds and cross-checks this encoding at every frame change, every 65,536 moves of the extension and the compact endpoint. Lean compares **16,398 snapshots at 16,391 clocks**, including the inherited state, both sides of every transfer and both encodings of the last state.

The 16,396 new aligned snapshots contain 6,591,132 occupied tile slots across all clocks. Their data expressions use 80,863 new tile literals and 346 inherited values. Sharing these values reduces the source size from 1,764,710,024 to 251,151,412 bytes (85.77%). This comparison excludes the inherited snapshot, final repack, declaration headers and proof text.

Import `Mega24.LLRRRRLRRLRLRLRR` for the trajectory alone. The root module also exposes the endpoint classification and support count.

```lean
import Mega24

open AtlasFrontier.Mega24
open AtlasFrontier.Mega24.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check exact_horizons
#check pose
#check possible
#check optimal_origins
#check minimum
#check support_count
```
