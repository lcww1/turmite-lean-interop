# Does a shared witness survive the initial waits?

[Short results](RESULTS-WAITS.md) · [General lemmas](GapBlank/Shared.lean) · [Survey](waits45.csv) · [Interval data](waits-intervals.csv)

Consider a blank walk with translating observations from time *T*, least lag *p* and displacement *d*. At offset *i* the start is *S = T + i*. The test for a positive multiplier *m* compares lag *mp* and displacement *md*. We only count these candidates. Arbitrary incompatible vectors and lags are outside the question.

A witness is a **physical cell on the earlier board** in the forward sweep of the tight departure rectangle where the phase differs from the phase at its translated partner on the later board. Copy numbers can differ between tests. A **wait** is a failure before the first success. An **interruption** is a failure between two successes. A peak is the largest number of simultaneous interruptions on a given walk. The translating model predicts eventual success for every multiple.

## What changes

For each start with at least two interruptions, intersect the witness sets of the interrupted tests. Then include the tests still waiting. The [45-word comparison](scan_waits.py) is numerical. Its 464 original intervals have 1,074 subdivisions by interrupted multipliers, witness sets and first reasons for rejection. One extra cut records a change in which argument applies, giving 1,075 exported rows.

| Effect of including waits | Word–start pairs |
| --- | ---: |
| Already empty | 7,824 |
| Last shared witness disappears | 2,000 |
| Fewer witnesses remain, at least one survives | 284 |
| Identical nonempty set | 148,116 |
| Total | 158,224 |

Exactly **9,824** starts then have no common cell. The new losses split into 260 on `LLLRLRLRLLRRLLRL`, 78 on `LLRRRLLRLRLLLRR` and 1,662 on `LRLRLRRLRRRLLRL`. The middle case is also a [proof from blank](Ten/Waiting.lean). During offsets [94,172), the previously successful multipliers 2 and 4 share (106, −81). Multiplier 3 is still waiting and its sweep misses that cell. On the first rule, offset 959 illustrates both reasons a cell can be rejected. Multiplier 17 misses two candidates and finds equal phases at the other two.

At all **35,774 peak starts** the full nonempty set survives unchanged. In 28 of the 45 words a cell can be kept fixed across *all* peak starts. The quantifier reversal matters even within one peak interval, as the example below illustrates. These counts are for the selected overlap survey, with one vote per spelling and physical start. We do not infer a general law about maxima.

## Two proof methods

1. [Nesting](GapBlank/Shared.lean). Suppose the test of lag *q* passes at *S + q*. A disagreement in a later copy at *S* would still be present at *S + q*. In the original copy the only possible disagreement is the first one on a ray, so witnesses are exactly the nonregular sites there. [Regularity](GapBlank/Stable.lean) is independent of the multiplier. If two tests both pass one of their own lags later, the shorter test's witness set is contained in the longer one's by inclusion of their original tight rectangles. Divisibility plays no role. To include a waiting test one can use **any** smaller interrupted test satisfying these conditions with it. The numerical schedules satisfy this sufficient condition at 145,516 starts, including 34,140 peaks. At 2,236 of those starts the original intersection was already empty.
2. [Last disagreement](GapBlank/Terminal.lean). On any ray with a discrepancy at the base lag, take the last such discrepancy. It exists because both boards have finite support. Its cell in copy *j* belongs to copy ⌊*j/n*⌋ after grouping into blocks of *n*. All subsequent comparisons agree. The same unequal digits therefore work for **every positive multiple**. Conversely a witness for all multiples includes the base test. At the remaining 1,634 peaks, multiplier 1 is interrupted and every shared site passes this last-disagreement check numerically. They occur on `LLRLRLRLRLLRLRRL` (144) and `LLLLRLLRRLLL` (1,490). The general existence theorem alone would only give one witness.

[First.lean](GapBlank/First.lean) puts these facts to use. If all multipliers from the least failing one up pass one of their own lags later, that first witness set is exactly the common set for all failures. If passing multipliers at earlier starts form initial segments, any interruption then implies one at the least failing multiplier. [Wait.lean](Sample418/Wait.lean) relates the stronger condition of a witness for *every* multiple to the absence of any passing rectangle at that start on a certified tail.

## Losing exactly one cell from blank

On `LRLRRLRRLRRLRLL`, the subject of the [five-way study](RESULTS-FIVE.md), the first observational translation starts at 905,365. At offsets [1520,1782) and [1786,1796) the interrupted multipliers are exactly 6 and 7. Multiplier 8 first passes at offset 3172. Adding the waits deletes **exactly one** physical witness at each of these **272** starts. The first window loses (−55,56) and the second loses (−56,55). In both, (−72,59) still explains every failed test.

[Lean](Sample418/Partial.lean) uses the earlier blank proof. Six passes one lag later, so its witnesses must lie in the original copy. The 18 extremal marks and two edges bound every potential nonzero partner at multiplier 8 or above. Only one partner is possible in each window, at multiplier 8. It has the same phase as the earlier cell. The numerical set sizes are 42 to 41 and 60 to 59. The proof identifies the set difference and a survivor without enumerating the entire set.

The other 12 partial losses in the survey occur on `LRLRLRRLRRRLLRL`. They remain numerical.

## Four corners from blank

For `LLRLRRLRLLLRR`, *T* = 2,855,905, *p* = 224 and *d* = (2,2). [The schedule](SHORT3000.md) has a finite ceiling on successful multipliers at offsets 0 through 2,408. During the first 252 starts the base lag fails. Thereafter any failure is at multiplier 19 or above, so adding one such lag always clears the last failure.

The [Lean proof](Sample418/Link.lean) gives a cell explaining every failed multiple at **each of the 2,409 starts**. Whenever an interruption is present, the complete intersection is unchanged by the waits. The maximum of three occurs in four windows, each at phases 165 through 168 of the period. Their shared cells are forced by two edges of the shortest failing rectangle and the nine extremal marks.

| Offsets, stop excluded | Interrupted | Still waiting | Unique cell |
| --- | --- | --- | --- |
| [1285,1289) | 19–21 | ≥ 22 | (−7,110) |
| [1957,1961) | 24–26 | ≥ 27 | (9,116) |
| [2181,2185) | 24–26 | ≥ 27 | (11,118) |
| [2405,2409) | 24–26 | ≥ 27 | (13,120) |

## Twenty-five interruptions, conditional on the entrance

For `LRLRLRRLLRRRL`, the proposed *T* is 81,813,319. The period is 184 and the displacement is (−2,−2). [ArrivalWithMarks](Peak25/Entrance.lean) requires the pose and field on a forward sweep of a 12 × 11 rectangle, plus an exterior condition with 20 nonzero extremal marks and dominance of the other relevant marks. These hypotheses are **open**. [Numerical replay](generate_peak25.py) finds 875,841 nonzero cells, 49 local nonzero cells and 8,278 relevant exterior marks.

Under those hypotheses, [Lean classifies every lag, start and displacement](Peak25/Schedule.lean). It rules out all incompatible lag and displacement pairs before we count the remaining multiples. The maximum is 25 at exactly 522 offsets, in [5402,5520), [5536,5704), [5770,5888) and [5904,6022). These give 13,050 interrupted tests. Multipliers 1–61 pass at each peak, 62–86 are interrupted and every multiplier ≥ 87 is still waiting until offset 7,544. [The intersection](Peak25/Reduction.lean) is exactly the set of witnesses for multiplier 62.

[The result extends below the peak](Peak25/Waits.lean). At each of the 7,544 starts before the final threshold there is a physical witness common to all failed multiples. Whenever any interruption is present, the intersection is unchanged by adding waits. Every failure has multiplier at least 42 and 42 × 184 = 7,728 already exceeds the threshold. The first-success times are nondecreasing in the multiplier, so the least failing multiplier must itself be interrupted whenever any larger one is.

A witness exists at each peak and **none works throughout the second window**. At [5536,5586) only (−538,−43) works. At [5586,5654) both that cell and (−539,−44) work, and (−538,−44) works exactly if its symbol at *T* is nonzero. At [5654,5704) only (−539,−44) works. [This changeover](Peak25.lean) needs no further assumption. [All nine exact site lists](Peak25/Sites.lean) use four additional nonzero interior phases. The 16,384-move [opening proof](Peak25/Opening.lean) took about 29 seconds with a peak process size near 590 MB on the M2. This is a feasibility check. It leaves 81,796,935 moves to the proposed entrance.

A [second benchmark](benchmark_peak25.py) checks just the final 16,384 moves to the proposed entrance, starting at a **numerically supplied** board at 81,796,935. The eight 2,048-move segments took about 40 seconds together on the M2. The generated Lean input was 2,142,265 bytes with 3,885 distinct nonzero tiles shared between snapshots. Treat these as single measurements under concurrent load. A uniform extrapolation of the two samples gives roughly 40–55 single-worker hours for the replay alone. Board growth, sharing, validation and scheduling make this a planning scale, not a bound. Neither this test nor the opening establishes the arrival hypotheses.

## Reproducing the numerical evidence

The numerical schedules start at the proposed *T*. Provided this is the first observation onset over all positive lags, there is no earlier rectangle, since a passing rectangle would give translating observations. This implication is proved for the blank examples. Elsewhere the proposed onset remains an input.

The [field calculation](gap_blank.cpp) uses the phase at *z* at time *T*, less the number of departures at *z + kd* in the first block for all *k ≥ 1*, modulo the alphabet size. Call this value *D(z)*. For multiplier *m*, writes into the partner during the next *m* blocks supply exactly the terms for *1 ≤ k ≤ m*. Thus the physical discrepancy at *T* is equivalent to *D(z) ≠ D(z + md)*. Matched writes preserve that comparison at later starts. The subtraction is important even for a blank partner at *T*.

Reflect axes so motion is nonnegative. Both edges of each base interval are nondecreasing. Each interval spans at least *speed − 1* coordinate units because the ant moves by unit steps, reaching the translated origin one step after the final departure. The scanner checks both facts across all shape changes and the period boundary. A stationary coordinate has constant bounds. A candidate on a swept rectangle lies beyond these lower edges and, if the comparison is unequal, is either a defect (nonzero *D*) or a predecessor of one. On each moving axis let *L* be the smallest base lower edge and *H* the largest defect coordinate. Take the maximum of the schedule limit and *1 + floor((H − L)/speed)* over moving axes. Indeed the upper edge at multiplier *m* is at least *L + speed − 1 + (m−1) speed*, which reaches *H* by this bound. At or beyond it all possible candidates meeting the lower edges lie in the original enlarged rectangle on the moving axes. A stationary axis retains its usual interval test. Every translated partner lies beyond the defects. This proves stabilisation for the supplied translating model. [The earlier calculation](GAP-BLANK.md) supplies the schedule limit. In the interval data each rejection records the smallest rejecting waiting multiplier and whether the site was outside its sweep or had equal phases.

The [second implementation](waits_direct.cpp) uses two physical boards in the original coordinates. It checks positions, headings and readings through the finite comparison horizon, forms tight moving rectangles and tests actual translated copies. The inputs shared with the field calculation are the proposed clocks, drifts, periods and bounds. For each multiplier it compares the boards at *T* and *T + mp* and reuses their discrepancies under the verified finite translation. It matched all 4,855 finite schedules, including solitary interruptions, a passing test at the last checked start, and every overlap interval, common set and first rejection. Finite agreement does not certify the proposed infinite tails.

```sh
export LEAN_NUM_THREADS=1
python3 -B scan_waits.py --direct
python3 -B verify_peak25.py --input --replay
python3 -B waits.py --output waits.html
python3 -B benchmark_peak25.py --segment 2048
# Includes the substantially larger blank replay for period 224
lake build Sample418.Link Sample418.Partial
```

The [overlap table](SHARED.md) and these checks use the same literal phase, orientation and counting convention. The tested Golly bridge supports words up to length eight. It cannot independently settle these longer examples.
