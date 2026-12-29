# A verified blank walk through 8,388,608 moves

[Lean continuation](Mega8/LLRRRRLRRLRLRLRR.lean) · [Endpoint and support](Mega8.lean) · [Previous endpoint](MEGA4.md) · [Four priorities](PROGRESS.md)

After **8,388,608 moves**, `LLRRRRLRRLRLRLRR` is at **(−112, 36), facing south**. Its tape has **46,183 nonzero cells**. Lean reuses the [4,194,304-move prefix](MEGA4.md), verifies another 4,194,304 moves from that state, and [identifies the complete endpoint](Mega8/LLRRRRLRRLRLRLRR.lean#L381-L390). Reaching the proposed Atlas entrance at 102,375,435 still requires **93,986,827 moves** and an entrance check.

## When each frame first fails

For each frame, [`exact_horizons`](Mega8.lean#L18-L26) proves that all writes in the first *n* moves from blank fit if and only if *n* is at most the clock in the table. The last move writes its departure, so its landing may lie outside. The following move needs the larger frame.

| Old frame | First landing outside | Clock | Side added | Split of 512 moves |
| --- | --- | ---: | --- | ---: |
| 208 × 224 | (−105, −30) | 4,280,893 | West | 61 + 451 |
| 224 × 224 | (−8, 120) | 5,127,144 | North | 488 + 24 |
| 224 × 240 | (−121, 26) | 6,288,697 | West | 313 + 199 |
| 240 × 240 | (104, 15) | 6,415,763 | East | 403 + 109 |
| 256 × 240 | (−13, −105) | 6,689,230 | South | 462 + 50 |

Each change adds one row or column of 16 × 16 tiles. A [checked transfer](Continue/Bridge.lean) preserves the whole tape, location and heading. At the second crossing the northern extension preserves all tile keys. The other four crossings require new keys. The continuation has 8,187 intervals of 512 moves and ten shorter intervals, grouped into 261 proof blocks. Blocks split at both 16,384-move boundaries and first exits.

## How small can the final frame be?

The [extrema and blank margins](Mega8.lean#L35-L70) give the least rectangle containing the support at the endpoint, **[−134, 118] × [−110, 135]**, with inclusive coordinates. It spans 253 columns and 246 rows. Requiring multiples of 16 increases the minimum dimensions to **256 × 256**.

The final aligned frame already achieves that minimum. There are four possible west coordinates (−137 through −134) and eleven south coordinates (−120 through −110) for a frame of that size containing the support. [Only the existing origin](Mega8.lean#L110-L118), (−136, −120), also keeps the new box inside the aligned one. Consequently `tight` and `reduced` are [aliases](Mega8/Compact.lean) of the frame and snapshot. No second encoding or cellwise repack is needed. Padding the previous aligned frame also requires [at least two tile columns west and one strip on each other side](Mega8.lean#L97-L106).

## Counting the nonzero cells

The [support enumeration](Mega4.lean#L7-L56) characterizes all nonzero cells of a sparse snapshot on the infinite plane and proves that its list has no duplicates. The [segmented count](Mega8.lean#L120-L154) evaluates 16 bands of 16 rows each. The offset of every right band is checked against the end of its left neighbour by [`Repack.joinCount`](Repack.lean), so no band can be skipped or counted twice.

| Rows from the south, in order | Nonzero cells in the four successive bands |
| --- | --- |
| 0–63 | 200, 1,685, 2,753, 3,044 |
| 64–127 | 3,180, 3,393, 3,567, 3,576 |
| 128–191 | 3,711, 3,718, 3,582, 3,382 |
| 192–255 | 3,333, 3,081, 2,702, 1,276 |

Their sum is **46,183**. An independent simulation counted **49,254 distinct departure sites**. A visited site can return to phase zero, so the historical count exceeds the support by 3,071.

## Reproduction

From `studies/atlas-cohort` run `python3 -B verify_mega8.py`. Add `--workers 4` to run up to four independent Lean snapshot checks concurrently on a machine with sufficient memory. The default is one. Add `--fresh` to request kernel replay of the complete import closure.

The [generator](generate_mega8.py) keeps a single tape of packed tiles keyed relative to the previous frame. It updates one phase per physical move, converting keys at the five exits. The [verifier](verify_mega8.py) checks the generated sources, the 8,197 interval lengths, 8,541 named declarations and 15 malformed plans. A second implementation rotates an integer direction vector, tracks unreduced counts from blank and reconstructs the full cell tapes. It compares 8,204 snapshots at 8,198 distinct clocks, including the inherited state, both representations at each exit and the final alias. Tests include damaged tiles, changed headings, incorrect split lengths and a shifted frame.

The 8,202 new aligned snapshots contain 1,542,641 occupied tile slots in aggregate. Their declarations use 40,275 new tile literals and 148 inherited values. The data expressions occupy 62,128,788 bytes, an 84.78% reduction relative to 408,152,606 bytes of independent literals. This measures source size only. It excludes the imported handoff, final aliases, declaration headers and proof text.

Import `Mega8.LLRRRRLRRLRLRLRR` for the continuation alone. For the complete result use

```lean
import Mega8

open AtlasFrontier.Mega8
open AtlasFrontier.Mega8.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check exact_horizons
#check exact_support
#check minimum_tiled
#check compact_origins
#check support_count
```
