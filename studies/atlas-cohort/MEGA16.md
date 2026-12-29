# A verified blank walk through 16,777,216 moves

[Lean continuation](Mega16/LLRRRRLRRLRLRLRR.lean) · [Endpoint and support](Mega16.lean) · [Previous endpoint](MEGA8.md) · [Four priorities](PROGRESS.md)

After **16,777,216 moves** from blank, `LLRRRRLRRLRLRLRR` is at **(−64, −98), facing north**. Its tape has **73,577 nonzero cells**. Lean reuses the [first 8,388,608 moves](MEGA8.md), verifies another 8,388,608 and [identifies the entire final state](Mega16/LLRRRRLRRLRLRLRR.lean#L725-L734). The proposed Atlas entrance at 102,375,435 still requires **85,598,219 moves** and an entrance check.

## When each frame first fails

For each old frame, [`exact_horizons`](Mega16.lean#L19-L37) proves that the first *n* writes fit precisely when *n* is at most the clock shown. Each move writes its departure cell. Its landing can lie outside the frame because the next write occurs one move later.

| Old frame | First landing outside | Clock | Side added | Split of 512 moves |
| --- | --- | ---: | --- | ---: |
| 256 × 256 | (4, 136) | 8,589,584 | North | 272 + 240 |
| 256 × 272 | (−137, 28) | 8,895,449 | West | 473 + 39 |
| 272 × 272 | (120, 19) | 9,090,459 | East | 411 + 101 |
| 288 × 272 | (−19, −121) | 9,518,838 | South | 246 + 266 |
| 288 × 288 | (−153, 12) | 11,655,661 | West | 493 + 19 |
| 304 × 288 | (136, 37) | 13,126,051 | East | 419 + 93 |
| 320 × 288 | (−14, 152) | 13,420,056 | North | 24 + 488 |
| 320 × 304 | (−29, −137) | 13,606,286 | South | 398 + 114 |
| 320 × 320 | (−169, 28) | 16,306,905 | West | 217 + 295 |

Each extension adds one strip of 16 × 16 tiles. The [transfer proof](Continue/Bridge.lean) preserves the tape, position and heading through each change. Both northern extensions keep the existing tile keys. The seven others require new keys. Splitting at exits yields 16,375 intervals of 512 moves and 18 shorter intervals. The 521 proof blocks end at multiples of 16,384 moves or at an exit.

## Why moving the origin saves a column of tiles

The [nonzero extrema and empty margins](Mega16.lean#L44-L81) determine the least rectangle containing the final support. Its inclusive bounds are **[−172, 147] × [−151, 160]**, a span of **320 × 312** cells. The [minimum tiled dimensions](Mega16.lean#L94-L104) are therefore **320 × 320**.

Padding the inherited frame while preserving tile alignment requires [at least three strips west and two on each other side](Mega16.lean#L107-L116). That yields **336 × 320**, with origin (−184, −152). The support reaches neither vertical edge, leaving 12 blank columns on the west and four on the east. Shifting the western boundary 12 cells east and removing those 16 blank columns saves a full column of 20 tiles. The [repack proof](Mega16/Compact.lean#L39-L48) compares the decoded tapes over the entire larger frame in twenty bands of 16 rows each and proves that the pose agrees.

A minimum tiled frame covering the support must start at x = −172. Its southern edge may lie at any of nine coordinates from −159 through −151. [Only (−172, −152)](Mega16.lean#L120-L128) keeps the whole smaller frame inside the larger one. This comparison concerns the final tape. The earlier trajectory enters the proof through the larger aligned frames.

## Counting the final support

The [support enumeration](Mega4.lean#L7-L56) lists exactly the nonzero cells on the infinite plane, without duplicates. Lean [counts twenty adjacent bands](Mega16.lean#L132-L177) in the smaller frame. [`Repack.joinCount`](Repack.lean) checks the shared boundary of each pair of bands before adding their totals.

| Rows from the south, in order | Nonzero cells in the four successive bands |
| --- | --- |
| 0–63 | 1,080, 2,735, 3,525, 3,718 |
| 64–127 | 3,953, 4,099, 4,182, 4,267 |
| 128–191 | 4,412, 4,657, 4,613, 4,604 |
| 192–255 | 4,457, 4,315, 4,171, 4,164 |
| 256–319 | 3,996, 3,453, 2,670, 506 |

The sum is **73,577**. An independent Python walk counted **78,667 distinct departure sites**, of which 5,090 had returned to phase zero. Only the nonzero support count is proved in Lean.

## Reproduction

From `studies/atlas-cohort`, run `python3 -B verify_mega16.py`. The default uses one Lean process at a time for snapshot comparisons. Add `--workers 4` for up to four concurrent comparisons on a machine with enough memory. After the build, `LEAN_NUM_THREADS=4 lake env leanchecker --verbose Mega16` replays the declarations introduced by the 525 new modules. To request replay of the complete import closure, add `--fresh` to the Python command.

The [generator](generate_mega16.py) reuses the [packed checkpoint code](generate_mega8.py). The [verifier](verify_mega16.py) checks the generated sources, the 16,393 interval lengths, the axiom dependencies of 17,044 named declarations and 15 malformed plans. Its second implementation tracks unreduced visit counts from blank and rotates an integer direction vector. It updates a separate byte encoding for changed cells, rebuilding and cross-checking the entire encoding at each change of frame and every 65,536 moves. Lean compares 16,404 snapshots at 16,394 clocks, including the inherited state, both sides of every transfer and both encodings of the endpoint. Each batch imports only the blocks it needs. [Negative tests](Mega16.lean#L181-L236) include stale and missing tiles, incorrect splits, a shifted frame and changes to the pose.

The 16,402 new aligned snapshots contain 4,726,555 occupied tile slots in aggregate. Their data expressions use 80,833 new tile literals and 214 inherited values. They occupy 185,854,394 bytes versus 1,264,695,626 for independent literals, an 85.30% reduction in source size. This comparison excludes the inherited snapshot, final repack, declaration headers and proof text.

Import `Mega16.LLRRRRLRRLRLRLRR` for the trajectory alone. For the complete endpoint use

```lean
import Mega16

open AtlasFrontier.Mega16
open AtlasFrontier.Mega16.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check exact_horizons
#check exact_support
#check minimum_tiled
#check compact_origins
#check support_count
```

## Exact representation with partial boundary tiles

The [general encoding theorem](Balance/Encode.lean) also gives the converse to the two support bounds. [`Balance.Sixteen.possible`](Balance/Sixteen.lean) proves that **any** frame can encode this endpoint exactly if and only if it contains [−172, 147] × [−151, 160] and allows at least four bits per phase. The origin has phase 15.

With partial boundary tiles allowed, the minimum logical area is **99,840 cells**, uniquely attained at (−172, −151) with width 320 and height 312. This saves eight logical rows compared with the whole-tile rectangle. Both still need 20 × 20 tile positions. Run `python3 -B verify_fit16.py` to replay this application and the negative examples. The [balanced trials](BALANCE.md) measured the earlier endpoints.
