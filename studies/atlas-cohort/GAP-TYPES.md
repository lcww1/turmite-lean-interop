# When the rectangle test fails again

[Lean entry point](GapTypes.lean) · [Last-failure criterion](LAST-FAILURE.md) · [Provenance](REVIEW24504.md) · [Pinned scan](gap-scan.csv) · [Audit](verify_gap_types.py)

**A gap can disappear for 32 consecutive lag multipliers, then return.** For `LLRLRLRLRLLRLRRL`, lag 310 gives four gaps. Multipliers 8–39 give none. At 40 one gap returns, at 41 there are two, and from 42 onwards there are none. These are gaps in the success of [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). The head continues its regular motion throughout.

The results below are **conditional Lean theorems** about three primitive rules from the [Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv). They use the literal rules, a north-facing start on a blank board and physical move counts. The entrances were recovered by numerical replay. Lean checks the consequences of each entrance. Only the first 16,384 moves of the third case have a new proof from blank here. The visit-count ledger is unchanged.

## Which gaps can a different lag fill?

**None.** At any start, existence of a successful rectangle for *some* positive lag and displacement is equivalent to success at the least lag with its stated drift. This conclusion, the least lag and the exact full observation onset require just the local hypothesis `Arrival T`. Computing the schedule for *each particular* larger lag below uses an additional field hypothesis.

| Lean namespace | Rule | T | Least lag p | Drift d | First success | First permanently successful start |
| --- | --- | ---: | ---: | --- | ---: | ---: |
| [Unequal](GapTypes/Unequal.lean) | `LRLLLRLRRLLLLLR` | 24,184,077 | 928 | (−6, −6) | 24,185,270 | 24,186,184 |
| [Four](GapTypes/Four.lean) | `LLRLRLRLRLLRLRRL` | 43,314,596 | 310 | (3, −3) | 43,314,598 | 43,315,834 |
| [Seven](LastFailure/Seven.lean) | `LLLLRLLRRLLL` | 75,970,884 | 404 | (−2, 2) | 75,971,286 | 75,974,114 |

A gap is a maximal failed interval after a success. The initial wait is excluded. Write the absolute start as *S = T + r + kp*, with *0 ≤ r < p*. At the least lag, the height of residue *r* is the first successful cycle *k*. Each interval below includes its left endpoint and excludes its right endpoint.

| Rule | Residue ranges and heights | Gap mechanism |
| --- | --- | --- |
| Unequal | [0,251) 3 · [251,265) 2 · [265,531) 1 · [531,539) 2 · [539,641) 1 · [641,928) 2 | Two rises of one. Both gaps start in cycle one. The first lasts 8 starts, the second crosses the cycle boundary and lasts 538. |
| Four | [0,2) 1 · [2,272) 0 · [272,308) 4 · [308,310) 0 | One rise of four. A gap of length 36 repeats four times, one lag apart. |
| Seven | [0,104) 1 · [104,402) 8 · [402,404) 0 | One rise of seven. A gap of length 298 repeats seven times, one lag apart. |

### What the local hypothesis says

At *T* the pose must be exact. The phase field must equal the corresponding packed tape everywhere in the union of the specified inclusive panel and all its nonnegative translates by *d*. This includes every implied blank, even beyond the packed frame. Counts of nonzero phases on the full board are numerical. No values outside this sweep are assumed for the results above.

| Tape | Head and heading | Swept panel | Nonzero in sweep / full board | Conflicts | Distinct runs of one-period boxes |
| --- | --- | --- | ---: | ---: | ---: |
| [Unequal](GapTypes/UnequalData.lean) | (−37, −248) west | [−60, −36] × [−262, −243] | 145 / 205,889 | 80 | 24 |
| [Four](GapTypes/FourData.lean) | (−88, −280) south | [−89, −77] × [−296, −279] | 77 / 238,857 | 21 | 12 |
| [Seven](LastFailure/SevenData.lean) | (−36, 472) north | [−46, −36] × [471, 483] | 60 / 387,901 | 6 | 9 |

The panel includes the departure just before *T*. At that cell the post-write phases at *T* and at its translate at *T+p* differ. Equal preceding observations would have forced equal writes. This proves sharpness at lag *p*. [Spectrum](GapTypes/Spectrum.lean) combines this witness, a least-period test on the translated path and the earlier [clock](FinalR/Clock.lean) and [rectangle reduction](Corner/Reduction.lean) results. Every eventual positive **position** lag is a multiple *mp* with displacement *md*. For **full observations** every such pair works precisely from *T* onward. This does not locate the earliest position onset. Reducing any successful rectangle to lag *p* then gives [the complete sets of possible starts and of gap beginnings](GapTypes/Starts.lean).

## What happens at a prescribed multiple?

The [tables](GapTypes/Multiples.lean) and [tail simplifications](GapTypes.lean) assume **both** `Arrival T` and `Extra` for their rule. Each row gives the first successful offset *i = S − T* at lag *mp*, followed by all subsequent failed intervals of offsets. All other starts after the first succeed. A dash means uninterrupted success from that offset. These ranges cover every positive multiplier.

| Rule | m | First offset | Later failed offsets [start,stop) |
| --- | ---: | ---: | --- |
| Unequal | 1 | 1193 | [1459,1467), [1569,2107) |
| | 2 | 2395 | [3955,3963), [4243,4251) |
| | 3 | 2409 | [2611,4265), [4353,5179), [5395,6331) |
| | ≥4 | 6437 | — |
| Four | 1 | 2 | [272,308), [582,618), [892,928), [1202,1238) |
| | 2 | 2 | [154,620), [892,1240) |
| | 3 | 1240 | [1320,1548) |
| | 4 | 1548 | [1704,1858) |
| | 5 | 1858 | [2442,2478), [2752,2788) |
| | 6 | 1860 | [1940,2788), [3062,3100), [3254,3412) |
| | 7 | 3412 | [3490,3722), [3800,4028), [4184,4340) |
| | 8–39 | 4340 | — |
| | 40 | 4340 | [4494,4648) |
| | 41 | 4652 | [4804,4960), [5232,5268) |
| | ≥42 | 5268 | — |
| Seven | 1 | 402 | [508,806), [912,1210), [1316,1614), [1720,2018), [2124,2422), [2528,2826), [2932,3230) |
| | 2 | 806 | [850,1614), [1720,2422), [2528,3230), [3336,3634), [3678,4036) |
| | 3 | 4038 | — |
| | 4 | 4038 | [4082,4440) |
| | ≥5 | 4440 | — |

A least-lag failure remains a failure at every multiple. It can be absorbed by a longer initial wait or merged with other failed intervals. This explains how a multiplier can have *fewer* gaps while ruling out *more* starts.

**When do all admissible lags work simultaneously?** With both hypotheses, every pair *(mp,md)* for positive *m* succeeds at the same start *S* exactly when *S* reaches **24,190,514** for Unequal, **43,319,864** for Four, or **75,975,324** for Seven. Before that, multiplier 4, 42 or 5 respectively witnesses failure. Each smaller multiplier has already had its last failure by the stated cutoff. The [audit](verify_gap_types.py) checks these three corollaries in Lean.

### Why larger lags need more information

An *mp*-step box can reach far outside the original sweep. A mark that the head never reads can obstruct this larger box, as in [McNamara’s exact-footprint discussion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) crediting Hao Ke. Our question concerns all start times and multipliers for the rectangular test. We make no priority claim for the underlying highways, the test or the unread-mark observation.

Reflect coordinates so that the diagonal drift becomes *(u,u)* with *u > 0*. Write *Q* for the quadrant in the table and call the half-plane *X − Y > c* the unread side. Lean checks that every departure from *T* lies on the other side and every departure from the first possible successful start lies in *Q*.

| Rule | (X,Y) | u | Q | c | Numerical unread nonzeros in Q | Extremal sites |
| --- | --- | ---: | --- | ---: | ---: | ---: |
| Unequal | (−x,−y) | 6 | X ≥ 46 and Y ≥ 251 | −193 | 1,810 | 15 |
| Four | (x,−y) | 3 | X ≥ −89 and Y ≥ 281 | −364 | 8,159 | 23 |
| Seven | (−x,y) | 2 | X ≥ 38 and Y ≥ 473 | −428 | 698 | 9 |

The additional [`Extra` hypotheses](GapTypes/Obstacles.lean) are field conditions at *T*.

* Every listed site is on the unread side and has nonzero phase. The lists use original physical coordinates.
* Every unread-side nonzero in *Q* has a listed site weakly to its left and weakly above it in the reflected coordinates.
* In the rest of *Q*, every site outside the original sweep is blank.

Let *Rᵣ* and *Bᵣ* be the largest *X* and smallest *Y* in the one-period departure box at *T+r*. For *S = T+r+kp* at or after the first possible start, put *H = Rᵣ + (k+m−1)u* and *L = Bᵣ + ku*. The [two-edge test](GapTypes/Edges.lean) finds an obstruction precisely when a listed site satisfies

```text
X ≤ H + jmu     and     L + jmu ≤ Y     for some integer j ≥ 0.
```

One division suffices. Try the largest possible *j*, namely floor((Y−L)/(mu)), rejecting negative values. The separating line forces the other two edges to hold automatically. A leftward and upward replacement preserves both inequalities, justifying the compression to extremal sites. A successful rectangle would propagate the unread mark forever, contradicting finite support. Conversely, when all listed sites miss, the unread part of the sweep is blank and phase agreement on the rest follows by iterating one-period agreement. See [the equivalence proof](GapTypes/Power.lean) and [its finite checks](GapTypes/Check.lean).

This explains the different geometries. At the two unequal gap beginnings, the starting box itself catches (−64, −251) and (−65, −254) respectively. For Four the mark (−68, −290) is encountered three translates ahead, then two, then one, then directly. For Seven the mark (−60, 486) similarly goes from six translates ahead to zero. The new gap at multiplier 40 for Four begins when the enlarged box reaches (81, −323) directly. At multiplier 41 the two gap beginnings reach (87, −327) and (91, −329).

The [table checker](GapTypes/Table.lean) verifies each interval across an entire run of residues with the same box. It checks finite time bounds of 7, 17 and 11 cycles respectively. After that the lower edge is above every mark, uniformly in the multiplier. For an unbounded multiplier range, each failure after the initial least-lag wait already includes a mark in the first box at the smallest multiplier. The box only grows to the right as the multiplier increases. Each success in that range already has its lower edge above all marks. For the finite range 8–39, a mark can also be too far right for the widest initial box and too low for even the smallest forward shift. These are proofs for whole ranges, independent of any sampled cutoff.

## Reproduction

From `studies/atlas-cohort` with the pinned Lean toolchain, run any of the following.

```sh
lake build GapTypes
python3 -B verify_gap_types.py
python3 -B verify_gap_types.py --numerical --fresh
```

The default audit checks 57 theorem dependencies, the short replay input and boundary tests including rejection of a false stabilization at multiplier 8. The numerical option replays each blank walk independently of Lean, reconstructs the local inputs and exterior sites, compares the [scan](gap-scan.csv) and computes conflicts using all four box edges without the extremal-site reduction. It checks all multipliers through 5, 43 and 6 respectively. The fresh option replays the root with all imports, including the older LLRL prehistory. To replay only the new modules against built imports use `lake env leanchecker --verbose GapTypes`.

```lean
import GapTypes
open AtlasFrontier.LastFailure
#check Unequal.starts
#check Four.gaps
#check Seven.any_lag
#check Diagonal.Solver.all
#check Four.multiples
#check Four.late
#check Seven.Opening.remaining
```

### Cost of the first Seven block

[`Seven.Opening.from_blank`](GapTypes.lean) proves the exact sparse tape after 16,384 physical moves. The head is at (6,4) facing north. [The certificate](GapTypes/Opening.lean) uses a 64 × 64 frame with four bits per cell, and `Seven.Opening.remaining` leaves **75,954,500** more moves to the proposed entrance. The two timings below are single observations under shared load on the M2, one Lean thread, Lean 4.37.1. The replay column uses a separate checker process for that module. They do not estimate the cost of later blocks after the board spreads.

| Moves per checkpoint | Source bytes | Build seconds | Replay seconds | Peak build RSS bytes |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 48,749 | 69.21 | 48.83 | 526,155,776 |
| 1,024 | 24,996 | 73.99 | 86.87 | 700,448,768 |

The checked-in block uses 512. After building, reproduce the comparison in temporary directories using the existing isolated-module harness.

```sh
LEAN_NUM_THREADS=1 lake env python3 -B - <<'PY'
import os
from pathlib import Path
from benchmark_sparse import measure
from generate_gap_types import opening
for spacing in (512, 1024):
    source = opening(spacing)
    result = measure(Path(os.environ['LEAN_SYSROOT'])/'bin', os.environ['LEAN_PATH'], source)
    print(spacing, len(source.encode()), *result)
PY
```

The output gives spacing, source and compiled bytes, build seconds and peak bytes, then replay seconds and peak bytes. To prove a full case from blank, the next useful milestone is an exact continuation that delivers the local sweep and the exterior bounds together. The two-rise case has the shortest outstanding prehistory of these three.
