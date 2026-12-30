# How late can gaps return on a blank walk?

[Lean proofs](GapBlank.lean) · [Search results](gap-blank.csv) · [Audit](verify_gap_blank.py) · [Seeded returns](GAP-RETURN.md)

**A gap returns at multiplier eight on blank `LLRL`.** Lean verifies the entire schedule, starting from the original blank board. For any fixed translating blank walk we also prove a finite bound beyond which no gap can return. Across different primitive rules the question of an unbounded return remains open. A numerical search found a return after 92 consecutive gapless multipliers.

A gap is an interval of failed starting times with a successful start on each side. We use [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/), allowing any axis-aligned rectangle containing the departures. A failed test is compatible with a translating head and full observation sequence. McNamara's [exact-footprint discussion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) explains why unread cells can matter. See the [earlier review](REVIEW24504.md) for attribution.

## A complete example from blank

The primitive word `LLRL` translates from *T = 256,241* with period 384 and drift (4,4). For multiplier *m*, test lag *384m* and drift *(4m,4m)*. The table gives offsets from *T* in physical moves. All ends of failed intervals below are **exclusive**. After the initial wait, every start outside the listed gaps succeeds.

| Multiplier | First success | Later failed offsets |
| --- | ---: | --- |
| 1 | 43 | [77,229), [461,613) |
| 2 | 647 | [799,1161) |
| 3–7 | 1161 | None |
| 8 | 1161 | [1613,1765), [1787,1799) |
| 9 | 1161 | [1183,1799) |
| 10 | 1799 | [1833,1929), [1951,1963) |
| 11 onward | 1963 | None |

The [original blank replay](LastFailure/Replay.lean) stores the entire tape at *T*. A [reusable checker](GapBlank/Boundary.lean) extracts the exterior information used by the [diagonal solver](GapTypes/Check.lean). From the first possible success the relevant quadrant is *x ≥ −48, y ≥ 50*. The departures satisfy *x − y ≤ −91*. On the other side of this line, ten extremal nonzero cells suffice. For each other such mark in the quadrant the checker finds a listed mark weakly to its left and above it. The remaining exterior cells on the active side are blank. The [table proof](GapBlank/LLRL.lean) and [gap theorem](GapBlank/Return.lean) require no entrance hypothesis. This reuses a classified rule and adds no row to the coverage count.

## A multiplier bound for every fixed blank walk

Assume full observations translate with positive period *p* and nonzero displacement *d* from *T*. Let *V* be the tight bounding box of the departures at times 0 through *T+p−1*. Let *M* be its larger side length in lattice cells. There exists one time *E ≥ T* such that

* all positive multipliers succeed at every start from *E* onward, and
* for every multiplier *m ≥ M*, success at a start *S ≥ T* is equivalent to *S ≥ E*.

Thus the largest possible interrupted multiplier is strictly below *M*. The bound can be loose. The theorem applies to either drift sign and includes zero components. It needs no primitivity assumption.

The [phase argument](GapBlank/Stable.lean) compares the entrance colour of a cell *z* with the eventual colour at *z + kd* at time *T + kp*. For large enough *k*, the pair at *z + kd* and *z + (k+1)d* are both blank at the initial comparison clocks *T* and *T+p*. Persistence of agreement makes successive terms equal from then on. Call *z* regular when this stable value equals its entrance colour. Taking a subsequence at multiples of *m* leaves the stable value unchanged. A rectangle succeeds exactly when every cell in the sweep of the tight departure hull is regular.

The [geometric argument](GapBlank/Limit.lean) takes a successful hull at *S* of length *mp*. Every later sweep lies in the strip or quadrant extending this hull in the moving directions. For *m ≥ M* the hull contains enough translated copies of its first departure to reach the leading edges of the history box. Any cell of the extension outside the hull stays beyond the history box under every forward shift. It is therefore regular. Success propagates to every later start and every positive multiplier. The [threshold proof](GapBlank/Cutoff.lean) combines this with the [existing eventual success theorem](Corner/Permanent.lean).

## The three late gaps of Four

For `LLRLRLRLRLLRLRRL`, [three equivalences](GapBlank/Four.lean) now replace the neighbouring and later successes in the [earlier tests](GAP-RETURN.md). Assume the local `Four.Arrival T` and blankness at *T* in *x ≥ 75, y ≤ −443*. A sufficient condition for that blankness is that every departure before *T* avoided the quadrant. Every positive copy of the six bracketing boxes lies there.

In each row the precise gap, including the two successful neighbours, is equivalent to **both** stated boxes being clear outside the local entrance sweep and the indicated cells being nonzero. Boxes are specified as (west, south, width, height).

| Multiplier and failed offsets | Two boxes to clear | Marks required |
| --- | --- | --- |
| 40, [4494,4648) | (−45,−453,126,131), (−44,−455,127,132) | (81,−323) |
| 41, [4804,4960) | (−42,−459,129,134), (−41,−461,130,134) | (87,−327) or both (87,−326) and (88,−327) |
| 41, [5232,5268) | (−38,−464,129,136), (−38,−464,130,135) | (91,−329) |

A numerical blank replay to *T = 43,314,596* verified the local entrance, the history bound, all 15,664 distinct exterior cells of the six boxes and phase two at all five marks. The Lean result for Four **remains conditional**. The proof for Seven still has a separate 75,954,500-move remainder.

## Numerical search over all multipliers

We reused the [3,931 proposals](gap-scan.csv) with *T + 2p ≤ 100,000,000* in the [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv). The [C++ search](gap_blank.cpp) replays from blank through *T+p*, checks the endpoint pose and assumes the proposed observation translation continues. This is a finite sample with a time cutoff. Its counts are numerical and refer to literal spellings.

| Spelling | Gap at multiplier 1 | Gap at some multiplier | Gap returns after at least one gapless multiplier |
| --- | ---: | ---: | ---: |
| Primitive | 15 | 96 | 50 |
| Repeated | 6 | 6 | 1 |
| All | 21 | 102 | 51 |

* **Longest intervening gapless run.** `LLLRLLRLRRRLRRLL`, *T = 32,941,419*, *p = 668*, *d = (−4,−2)*. Multiplier 90 has a gap at [4148,4258). Multipliers 91 through 182 have none. At 183 a gap returns at [4418,4736).
* **Largest interrupted multiplier.** `LRLRRLRRRLLLLRL`, *T = 53,604,984*, *p = 258*, *d = (−1,−3)*. Multiplier 230 has a gap at [12796,12900).
* **Shorter candidate for a blank proof.** `LLLLLLRRLRRR`, *T = 560,150*, *p = 98*, *d = (1,1)*. Interrupted multipliers are 24, 26, 32 and 60. The 27 clear multipliers before 60 make this a useful next case for the diagonal solver with exchanged coordinate axes.

### Reading the search output

The [CSV](gap-blank.csv) shares row order and rule keys with [gap-scan.csv](gap-scan.csv). In `schedules`, the entry `m:0-w:a-b:…` means an initial wait of *w* moves followed by gaps [a,b), … relative to *T*. The file retains multiplier 1 and every interrupted multiplier. Omitted positive multipliers have no gaps. Their initial waits may differ.

If *v(x)* counts departures in the first period, the stable colour at *z* is the sum of *v(z+jd)* for strictly positive *j*, modulo the word length. Indeed, after *k* periods the value is the entrance phase at *z+kd* plus the first *k* terms of that sum. Finite support and a finite period give the formula. The scanner subtracts these contributions from the entrance board to find the `defects`, the nonregular cells in the forward strip or quadrant of the first hull. This arithmetic and the search implementation are external to Lean.

Reflect coordinates so each component of the drift is nonnegative. For each start residue and defect let *K* be the last cycle satisfying both lower-edge inequalities, and *J* the earliest cycle satisfying both upper ones. A multiplier-*m* box at cycle *k* hits that defect in its sweep exactly when some *a = k + jm*, *j ≥ 0*, lies in [max(0,J−m+1),K]. For each *K* it suffices to keep the smallest *J*. The reported `cycles` is one past the largest retained *K*, or zero when there is none. The reported `limit` is one past the largest retained *J*, or one when there is none. From that multiplier onward only the lower edges matter. They move monotonically with the start, so the failure set is an initial interval. This data-dependent limit is separate from the general Lean bound.

## Reproduce

From this directory run

```sh
python3 -B verify_gap_blank.py
python3 -B verify_gap_blank.py --scan --numerical --fresh
```

The default builds the proofs, audits 30 declarations and checks all base schedules and summary counts. The scan option regenerates the CSV body in a temporary directory. The numerical option independently computes 330 lag-specific comparison fields from repeated physical trajectories, including all multipliers 1–196 for the longest return and multiplier 230 with its immediate neighbours. It also checks the local Four data. The fresh option invokes Lean's kernel checker on the full dependency graph.

```lean
import GapBlank
open AtlasFrontier.LastFailure

#check LLRL.multiples
#check LLRL.interrupted_iff
#check Diagonal.from_replay
#check GapBlank.criterion
#check GapBlank.threshold
#check GapBlank.no_late_gap
#check Four.patch41first
```
