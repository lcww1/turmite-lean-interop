# A conditional return after 92 clear multipliers

[Lean classification](Return92.lean) · [Local proof](Return92/Local.lean) · [Solver](Return92/Solver.lean) · [All 14 bands](return92-bands.csv) · [Audit](verify_return92.py)

For the primitive word `LLLRLLRLRRRLRRLL`, the proposed observation entrance is *T* = 32,941,419. One period takes 668 moves and translates by (−4, −2). Lean verifies the following **under two entrance hypotheses**.

* `Arrival T` gives the proposed head and field on the whole forward sweep of the local panel. Agreement on the starting panel alone would be insufficient.
* `Extra` gives the nine unread marks, domination of all relevant exterior marks and the blank complement outside the sweep in the active part of the quadrant.

[Local replay](Return92/Data.lean) checks 668 moves on a 19 × 18 panel from (−288, 169) facing west. The ten local discrepancies and thirteen hull profiles give a first rectangle at *T* + 60. Only multiples of 668 can work. The interrupted multipliers are **79, 80, 81, 82, 89, 90, 183 and 187**. There are nine interruptions because 81 has two. The full [table](return92-bands.csv) includes the initial waits and the unbounded last band. A clear multiplier has no interruption after its first pass. It can still have a long initial wait.

| Periods | First passing offset | Later failed offsets, upper endpoint excluded |
| ---: | ---: | --- |
| 90 | 4068 | [4148, 4258) |
| 91–92 | 4258 | none |
| 93–182 | 4260 | none |
| 183 | 4260 | [4418, 4736) |
| 184–186 | 4736 | none |
| 187 | 4736 | [4816, 4926) |
| 188 onward | 4926 | none |

In particular 91 through 182 give **92 consecutive clear multipliers**. All multiples first pass together at *T* + 4,926 = 32,946,345. This confirms a prediction in the [numerical scan](gap-blank.csv) conditionally. No maximality over other trajectories is implied.

## The change to the solver

[Diagonal coordinates](GapTypes/Diagonal.lean) now allow distinct positive physical step ratios. Multiply each signed coordinate by the other axis’s ratio and optionally swap the axes. The resulting X and Y increase by the same amount each period. Positive multiplication preserves and reflects order. Witnesses of extrema still come from physical cells. There is no assumption that all integer pairs in the scaled plane are physical.

Here X = −2*y*, Y = −*x*, and both increase by four. The relevant quadrant has X ≥ −346 and Y ≥ 288. Reads satisfy X − Y ≤ −608. A fresh simulation found 3,446 nonzero cells on the unread side in the quadrant. The nine extremal points used in the proof dominate them all. The counts and the arrival from blank were checked numerically. Lean checks the implications, including the complete schedule at unbounded multipliers.

For another rule choose a positive common step, and set `extraX` and `extraY` to the respective physical ratios minus one. For equal components both extras are zero. Use the corresponding weighted bounds and read line. The entry, finite profile check and band proof then use the existing interfaces.

```sh
python3 -B verify_return92.py --fresh --numerical
```

The numerical option simulates the entrance and separately compares the actual lag fields for multipliers 1 through 200. The [generator](generate_return92.py) proposes the local data. A blank proof would still have to connect the physical prefix to both hypotheses, including sites far from the narrow moving panel. This work does not start that long Lean replay.
