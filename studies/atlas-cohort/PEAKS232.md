# Opposite drifts select the same physical corner

[Seven blank proofs](SHORT3500.md) · [Period 224](Sample418/Link.lean) · [Period 232](Sample427/Link.lean) · [General corner theorem](GapBlank/Peak.lean)

Moving the R at position 8 of `LLRLRRLRLLLRR` to position 10 gives `LLRLRRLLLRLRR`. The [schedule comparison](Short3500/Compare.lean) is unusually strong. At equal offsets from their respective observation onsets, every successful multiplier for period 224 also succeeds for period 232. At **every** offset below 2,409 there are even two consecutive multipliers that work only for 232. From 2,409 onward every multiplier succeeds on both walks.

Compare multipliers, each in units of its own base lag and drift. The offsets do not identify equal physical times on the two walks.

## Geometry of the peaks

A peak maximizes the number of simultaneously interrupted positive multipliers over the entire walk. An interruption is a failed test with a success both earlier and later. At a given peak start, intersect all their sets of witnesses, using physical sites on the earlier board. The intersection here is always a singleton. It stays the same singleton when the tests still waiting for their first success are included.

| Base lag | Offset from observation onset | Interrupted multipliers | Only shared cell |
| ---: | --- | --- | --- |
| 224 | [1,285,1,289) | 19, 20, 21 | (−7,110) |
| 224 | [1,957,1,961) | 24, 25, 26 | (9,116) |
| 224 | [2,181,2,185) | 24, 25, 26 | (11,118) |
| 224 | [2,405,2,409) | 24, 25, 26 | (13,120) |
| 232 | [524,566) | 24, 25 | (−117,8) |
| 232 | [756,798) | 24, 25 | (−119,6) |

The observation onsets are 2,855,905 and 3,242,097 respectively. All six windows are [proved from blank](Sample427/Contrast.lean). No one physical cell works across all peak windows of either walk.

Both select the **south-east corner** of the tight departure rectangle of the least failing multiplier. The ant reaches the rightmost column and the bottom row separately. It never visits the selected intersection at or after the observation onset. A box can require a comparison at an unvisited corner carrying old ink.

## Why a corner jumps

The [general proof](GapBlank/Peak.lean) uses a marked corner at the least failing multiplier. Suppose that multiplier is interrupted and every failed or larger multiplier succeeds one of its own lags later. Then a single exposed mark at the corner pins the intersection. The smaller test forces the cell. Nesting makes it a witness for every larger failed test. The [260-loss example](LOSS260.md) shows what can happen when those later tests fail.

For the northeast drift, the oriented axes are *X = x* and *Y = y*. Multiplying the lag extends the right edge. For the southwest drift, *X = −y* and *Y = −x*. Multiplying the lag extends the bottom edge. In either coordinate system, a corner has maximal *X* and minimal *Y*. If two starts have the same base phase and are *k* periods apart, with multipliers *m* and *n*, the [displacement theorem](GapBlank/Peak.lean) gives

$$
\Delta X = (k+n-m)u,\qquad \Delta Y = ku,
$$

where *u* is the positive step in the solver's oriented coordinates. The corner therefore translates by precisely *k* base drifts **if and only if** the multiplier is unchanged.

* At lag 224, three periods elapse between the first two windows. The least failing multiplier rises from 19 to 24. The corner moves by (16,6), including an extra ten columns beyond the drift. It follows the drift on the next two transitions.
* At lag 232, the least failing multiplier stays at 24. The second window is exactly one period later, and the corner moves by (−2,−2).

This identifies the edge that changes with multiplier in these two walks. Drift reversal alone does not force a particular corner to carry a mark.

## Check

```lean
import Sample427.Link
open AtlasFrontier.Sample427
#check two_corners
#check geometry
#check jump
#check peak_shift
#check no_fixed
#print axioms geometry
```

Run `python3 -Bu verify_sample427.py --replay` from the study directory after building the component proofs. The [export](Sample427Corners.lean) compares all 84 new peak starts with the original [numerical survey](waits-intervals.csv). Tim McNamara’s rectangle criterion underlies both the proof and the survey.
