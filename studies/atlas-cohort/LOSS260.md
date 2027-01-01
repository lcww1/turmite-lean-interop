# Two ways to lose the last shared cell

[Lean statement](Lost260/Removal.lean) · [Absolute times](Lost260/Exact.lean) · [All multipliers](Lost260/Schedule.lean) · [Numerical comparison](WAITS.md)

For `LLLRLRLRLLRRLLRL`, adding the initial waits empties a previously nonempty intersection at **exactly 260 starts** among those with two or more interruptions. The Lean result is conditional on a [proposed entrance and exterior](Lost260/Entrance.lean) at *T* = 42,917,485. The corresponding absolute interval is **[42,918,444, 42,918,704)**. The long opening remains numerical.

At each of these starts the interrupted tests have multipliers 15 and 16. Every earlier-board cell that explains both failures fails to explain a third test. This third test is the least positive multiplier that has never passed. It is also the least **failed** multiplier for which the cell is no witness. The first six starts use 17. At offset 965, 17 passes and 18 has already passed, so the first waiting multiplier becomes 19.

## What the extra readings buy

A test at multiplier *m* uses lag 264*m* and displacement (2*m*, 2*m*). A witness is a physical site in any forward copy of the earlier tight departure rectangle whose phase differs from that of its partner on the later board. The copy index may depend on *m*. A shared witness explains every interrupted test at one start. Including waits requires it to explain every failed positive multiple there.

The hypotheses below are cumulative. The second and third equivalences describe the readings on the actual entrance board. They are not lower bounds for the cost of an arbitrary proof.

| Entrance information | Conclusion |
| --- | --- |
| Pose, field on the full forward sweep, exterior clearance and 20 extremal nonzero marks | Exact loss interval. The cell (−66,283) is shared before the wait and outside every copy of the waiting rectangle. |
| Nonzero readings at (−66,281) and (−64,283) | Necessary and sufficient for **both** removal mechanisms to occur at every loss. These are the two partners of (−96,251) for the interrupted tests. |
| All [eight interior readings](Lost260/Exact.lean), including those two, nonzero | Necessary and sufficient for the full lists below. |

The entrance places the ant at (−141,244) facing east. Its broad panel is [−142,−130] × [243,252] in inclusive coordinates. The quadrant has *x* ≥ −141 and *y* ≥ 245. In it, stationary ink with *x − y* > −375 is bounded by the 20 marks. Each listed mark is present and every stationary nonzero has a listed mark weakly left and above it. Every other nonzero in the quadrant must be on the panel sweep. The independent simulation finds 7,306 stationary nonzero cells and 26 other nonzero cells in this quadrant. These checks are numerical.

| Offset from T | First wait | Western sites | Eastern sites |
| --- | ---: | --- | --- |
| [959,965) | 17 | (−96,250), (−96,251) | (−66,282), (−66,283) |
| [965,1121) | 19 | (−96,251) | (−66,283) |
| [1121,1219) | 19 | (−96,251), (−95,251) | (−66,283), (−65,283) |

* **Equal readings inside.** Each western site is in the original waiting rectangle. Both readings are zero. For the interrupted tests the earlier site is blank and the later partner carries ink.
* **Outside every copy.** Each eastern site carries ink and is compared in copy 1 for the interrupted tests. For the first wait it lies east of copy 0 and south of copy 1 and all subsequent copies. At offset 959, for example, multiplier 17 reaches only *x* = −92 in copy 0. Copy 1 begins at *y* = 284.

There are six distinct earlier cells. Each mechanism accounts for 6 × 2 + 156 × 1 + 98 × 2 = **364 cell–start pairs**. The counts assume the eight interior readings.

## Why there are no other losses

1. [Entrance](Lost260/Entrance.lean) checks the 264 departures and their translation. The [35-row table](Lost260/Table.lean) covers every positive multiplier, with the last row representing all multipliers from 35 on. The general [schedule](Lost260/Schedule.lean) also excludes other lags and displacements.
2. [Windows](Lost260/Windows.lean) reduces the starts with at least two interruptions to six ranges. In the last four the nesting theorem extends every common witness to the waiting tests. In the first two the next test can fail again. Simply assuming that every witness lies in copy zero would lose the entire eastern mechanism.
3. The reusable [envelope theorem](GapBlank/Envelope.lean) bounds a disagreement using a marked boundary at **either** nonzero endpoint. The other endpoint can be blank. [Isolation](Lost260/Isolation.lean) excludes the neighbouring starts where the intersection is already empty. [Sites](Lost260/Sites.lean) confines all remaining witnesses to two strips and gives the exact ink tests for them.
4. [Removal](Lost260/Removal.lean) proves the two distinct obstructions. [The final theorem](Lost260/Exact.lean) states the result directly in physical time, with no finite search bound.

## The full census

[Lean](Lost260/Census.lean) also classifies every start with two or more interruptions, under the entrance and marked exterior alone. A check against the survey expands all six ranges, with no sampling.

| Shared cells when waits are added | Starts |
| --- | ---: |
| Already empty | 286 |
| Nonempty to empty | 260 |
| Identical nonempty set | 3,978 |
| Total | 4,524 |

The initially empty offsets are [955,959), [1,219,1,229), [1,483,1,751) and [2,011,2,015). There is no partial loss. From 2,015 on, all test multipliers pass one of their own lags later except at ten offsets. A direct check at (−80,263) bridges these exceptions. The maximum is **eight** interrupted multipliers, 13 through 20, exactly on [5,443,5,447). Their unique shared cell (−66,283) survives every initial wait. The same cell disappears when the first wait is included at offset 959.

## Check

From the study directory, run `python3 -B verify_loss260.py --input --replay` to regenerate the proposed entrance in Python, compare the exported schedules and all 4,524 overlapping starts and 728 rejections with an independent C++ walk and the survey, check axioms and replay the new Lean modules against their imports. Build the interactive view with `python3 -B loss260.py --output loss260.html` or use the [tracker](tracker.py) to include the companion pages.

```lean
import Lost260
open AtlasFrontier.LastFailure.Lost260
#check proposed
#check census
#check peak_site
#check first_rejection
#check both_iff
#check extra_iff
#print axioms physical
```

The rectangle criterion is Tim McNamara’s. The [earlier survey](WAITS.md) identified the candidate and these intervals. This study supplies a conditional proof of their extent and the two removal mechanisms. It does not add a blank classification to the ledger.
