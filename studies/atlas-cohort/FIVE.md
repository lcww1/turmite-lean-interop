# A complete five-way interruption proof

[Short note](RESULTS-FIVE.md) · [Exact lags](Five.lean) · [Full count](Five/Census.lean) · [Reusable theorem](../../docs/Interruptions.md) · [Numerical survey](SHARED.md)

Work with the literal word `LRLRRLRRLRRLRLL` from the north-facing blank state. Positive coordinates point east and north. On each step the ant reads the symbol, turns according to the indexed letter, increments the symbol modulo 15 and moves. A start is a number of completed moves. The smallest rectangle encloses the departure sites at *S* through *S + q − 1*. For a displacement *v*, compare the symbol at each *z* in each forward copy *j* of the rectangle at time *S* with the symbol at *z + v* at time *S + q*. The copy index translates the test region. It does **not** advance either time. Copy zero is the original rectangle.

The [rectangle predicate](Eleven/Rectangle.lean) allows any enclosing panel and requires a positive lag, nonzero drift, matching endpoint pose after translation, and the overlap and blank-space conditions. For a fixed translating observation tail, [Clash.free](LastFailure/Discrepancy.lean) makes existence of such a panel equivalent to absence of disagreements in every tight copy. The translation hypothesis matters. An arbitrary pair of matching patches is insufficient.

## From infinitely many tests to 17 intervals

The [ShortMillion proof](ShortMillion/LRLRRLRRLRRLRLL.lean) supplies the entrance, the least period 610, drift (−7, −5), and positional, incoming-heading, observational and first rectangle starts 905,361, 905,362, 905,365 and 905,465. Use offsets *i* from the observational start *T* = 905,365. Each positive integer *m* specifies lag 610*m* and displacement (−7*m*, −5*m*). [Five.schedule](Five/Schedule.lean) quantifies over **all** natural starts and lags and integer displacement vectors. Only the indicated positive multiples can pass.

[The entrance proof](Five/Entrance.lean) uses coordinates *X* = −7*y*, *Y* = −5*x*. Both increase by 35 per period. From offset 100, the paths lie within *x* ≤ −39 and *y* ≤ 106. On the far side *X − Y* > −873, no departure occurs from *T* onwards. The proof reduces the nonzero marks on that side within this quadrant to 18 extrema for deciding whether a rectangle fails. The reduction suffices for existence. Counting all disagreements requires more than the extrema.

The [schedule checker](Five/Table.lean) uses 25 constant-box stretches in a period, 13 cycles and 19 multiplier cases. The final case covers **every** *m* ≥ 19. Its upper-bound sentinel is zero. All intervals below include the first offset and exclude the last.

| Multiplier | First pass | Later failures |
| --- | ---: | --- |
| 1, 2 | 100 | None |
| 3 | 100 | [1186,1218), [3016,3048) |
| 4 | 732 | [2406,3172) |
| 5 | 122 | [1796,3172) |
| 6 | 100 | [1186,3172), [6066,6200), [6204,6222), [6258,6352), [6400,6662), [6666,6696) |
| 7 | 100 | [576,3172), [5456,6832) |
| 8 | 3172 | [3350,3612), [3616,3648), [4846,6832) |
| 9 | 3648 | [4236,6832) |
| 10–17 | 6832 | None |
| 18 | 6832 | [7286,7308) |
| ≥19 | 7420 | None |

The [generic interruption lemma](../../TurmiteInterop/Interruptions.lean) tests for a preceding and a subsequent pass at the same parameters. [Five.exact_lags and Five.peak](Five.lean) together identify the complete list at every start and its maximum. [Five.totals](Five/Count.lean) gives 1,536, 1,188, 1,480, 1,272 and 32 starts at multiplicities one through five respectively. These account for 13,600 interrupted pairs. [Five.all_multiples](Five/Starts.lean) shows that every positive multiple passes simultaneously if and only if the start is at least 912,785. The very last interruption ends 112 moves earlier.

## The peak and its witnesses

For each of the 32 peak starts, [Five.at_peak](Five/Starts.lean) partitions the multipliers into passing (1–2), interrupted (3–7), and still waiting (8 onwards). [Five.obstruction](Five.lean) proves a stronger statement about **failures**. At every such start, the original box (copy zero) contains the same 1 against 0 at (−72, 59) exactly for *m* ≥ 3, including the initial waits. [Five.smaller](Five/Third.lean) exhausts all possible witnesses at multiplier 3. From offset 3038 only that one cell remains. This proves [uniqueness over the whole peak](Five.lean).

The southeast corner has coordinates (*e*, 74 − 5*m*). The eastern edge *e* is −70, −71 and −72 at offsets [3016,3036), [3036,3038) and [3038,3048) respectively. In each column below read the first three symbols along the corner ray in order. Later symbols are zero.

| *m* | First 20 | Next 2 | Last 10 |
| ---: | --- | --- | --- |
| 3 | 0,0,0 | 1,0,0 | 1,0,0 |
| 4 | 5,0,0 | 4,0,0 | 5,0,0 |
| 5 | 5,0,0 | 1,0,0 | 0,0,0 |
| 6 | 4,1,0 | 1,0,0 | 0,0,0 |
| 7 | 0,0,0 | 0,0,0 | 0,0,0 |

[Diagonal.Tail.corner_changes](Five/Corners.lean) works for a one-sided diagonal tail without assuming a pass one lag later. It characterises every corner disagreement by a change on the transverse corner ray. [Five.changing](Five/Changes.lean) applies it here. At multiplier 6 in the first stretch, the southeast corner (−70, 44) and its neighbour (−70, 45) both compare 4 to 1. Their images (−112, 14) and (−112, 15) each compare 1 to 0. The lower site in **each** pair is the corner of its respective copy. [Five.adjacent and Five.copy_one](Five/Rows.lean) distinguish the neighbour and exhaust all second-copy disagreements.

For arbitrary cells, [Diagonal.Tail.literal](Five/Literal.lean) reduces the test to two edge inequalities, the strict diagonal bound and unequal entrance symbols. The relevant cells before translation lie inside a 50 by 36 lattice window. [Five.enumerates](Five/Literal.lean) proves that the filtered list contains exactly the physical clashing sites in each copy, without duplicates. For *m* ≥ 4, copies from index 2 on are west of the entrance support at all sites under consideration. For *m* = 3 use the preceding exact classification instead. [Five.sizes and Five.volume](Five/Census.lean) give 20 × 168 + 2 × 121 + 10 × 70 = 4,302 in the original boxes and 20 × 2 = 40 in their translates. These are counts of tuples (start, multiplier, copy, site).

Finally [Five.paint](Five/Paint.lean) proves, for every natural time, the only departures from (−71, 59), (−72, 59) and (−112, 14) occur at 670,878, 670,879 and 439,984 respectively. This separate proof inspects 885 existing replay intervals with a new departure test. An endpoint symbol alone could hide a complete cycle of prior visits.

## Reproduce or reuse

Run in this directory using the pinned Lean toolchain.

```sh
lake build Five.Rows
python3 -Bu verify_five.py --replay
python3 -Bu five.py --output five.html
python3 -Bu explore_2000.py --output paths385.html
```

Use the following for the optional history pass and its kernel replay. It repeats the core audit. The generator compares against the existing files by default in the verifier.

```sh
python3 -B generate_five.py --check
LEAN_NUM_THREADS=1 python3 -Bu verify_five.py --history --replay
```

The replay flag replays the study modules against their built imports. For an independent build of their upstream dependencies use a new checkout. A minimal Lean consumer can use these imports.

```lean
import Five.Rows

open AtlasFrontier.Five
#check schedule
#check exact_lags
#check peak
#check common_iff
#check corner_free
#check enumerates
#check sizes
#check copy_one
#print axioms volume
```

The [Python simulation](five.py) starts from blank, checks all 610 phases in subsequent translations, slides complete departure windows for the first 31 multipliers and compares literal boards for all 160 peak tests. [The audit](verify_five.py) checks those results against the [typed Lean export](FiveExport.lean), including every coordinate and both symbol values. The unbounded claims use the proofs.

## Attribution and review

The [Atlas record](https://github.com/lcww1/turmite-highway-atlas/blob/7e28d9014666872bacf8088e2a4939e0854f5dce/rules/15/LRLRRLRRLRRLRLL.md) supplies the original trajectory data and identifies the mirror in the Langton’s Ant Project. Tim McNamara’s translated rectangle criterion provides the test. See [credits](../../NOTICE.md), the [previous numerical prediction](scan_interruptions.py) and [earlier gap study](OPPOSITE.md). This work proves the whole schedule and identifies its witnesses for this literal word. It makes no priority claim for the orbit, the criterion or the numerical prediction.

In this run the core study and its dependencies also built from a clean 189-file source subset. Separately, replay against existing imports covered all 45 new study modules, including the optional history. The audit checked 87 declarations. The numerical replay matched the Atlas trace at all 610 phases, including incoming headings and symbols read.

Claude Code and Gemini via agy independently reviewed the supplied schedules and counting arguments in text. Both checked the totals and flagged the need to distinguish failure from interruption, a corner from a general witness, and a cell common to all tests from a sole witness in one test. Those reviews did not run Lean or inspect the implementation.
