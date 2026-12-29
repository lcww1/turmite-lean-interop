# One move from a repeating observation to a full rectangle

[Lean statements](SingleRight.lean) · [Interactive comparison](single-right.html) · [Verification and review](REVIEW6668.md) · [Atlas ledger](PROGRESS.md)

Consider the literal word **LᵏR** on a blank square lattice. For every **k ≥ 3**, its path starts translating one move before its full observations do. **One more move is necessary and sufficient** for a full rectangular certificate in the sense of Tim McNamara. Both gaps persist even if we can choose the period and the displacement.

Start at (0, 0) facing north, with positive *y* northward and every cell in phase 0. Time *t* counts completed moves. Read the old phase at the current site. Turn left for phases 0 through *k* − 1 or right for phase *k*, increment the phase modulo *k* + 1, and move one unit. A pose includes the incoming heading. A full observation includes the pose and the old phase. The comparisons translate the position only.

## Exact result

Write *p* = 16*k* + 4. For every positive lag *q* and every start *T*, each row holds at all steps from *T* onward exactly when **q = mp for an integer m ≥ 1** and *T* reaches that row’s threshold. In the rectangle row the predicate is existence of a certificate starting at *T*. Every spatial comparison uses displacement (−2*m*, −2*m*). Relative turns have no displacement parameter.

| Predicate | First time | L³R | L¹⁰R | L¹¹R |
| --- | ---: | ---: | ---: | ---: |
| Positions | 24*k* + 6 | 78 | 246 | 270 |
| Poses or relative turns | 24*k* + 7 | 79 | 247 | 271 |
| Full observations | 24*k* + 7 | 79 | 247 | 271 |
| Full rectangle | 24*k* + 8 | 80 | 248 | 272 |
| Least positive lag | 16*k* + 4 | 52 | 164 | 180 |

There are **three distinct times**. In the [13-letter study](THIRTEEN.md) all four thresholds differed. Reflection in the north–south axis gives the same times for **RᵏL** with displacement (2*m*, −2*m*). The [reflection lemmas](Corner/Reflection.lean) transport both directions of each equivalence.

At the first possible rectangle time, the **smallest panel by inclusion** for *m* periods is the following inclusive box.

> [−2*m*, 2] × [−2*m* − 3, −2], with dimensions (2*m* + 3) × (2*m* + 2).

For one period this is a **5 × 4** rectangle. Every competing panel at that time and lag must contain it. The theorem also guarantees a rectangle for every later start. The minimum size formula above applies at the first start.

The lower cutoff is sharp. The [theorem `clocks_iff`](SingleRight.lean) includes direct counterchecks for *k* = 0, 1 and 2. For the first two rules, the claimed translation fails right at the predicted start. For LLR, positions at 53 and 89 already differ by (−2, −2), one step before the claimed threshold of 54. The separate [LLR classification](../primitive-highways/README.md) has least lag 18.

## What was already known

The period and drift families have precedents. This proof makes no priority claim for those formulas or for the underlying highway patterns.

* Anahí Gajardo, Victor Lutfalla and Michaël Rao, [*Ants on the highway*](https://doi.org/10.1007/s11047-025-10018-9), [§4, Theorems 1 and 2 and Remarks 2 and 3](https://arxiv.org/pdf/2409.10124#page=9). For L²ʳR with *r* > 1 their initial patterns give a fundamental highway of period 16*r* + 2 and a harmonic one of period 32*r* + 4, with variants in Theorem 2. Remark 3 treats odd exponents from 5 upward. Lemma 1 supplies the elementary four-turn cycle used in the proof below. Our blank start selects the **longer** period for even exponents. The exclusion of a half-period below concerns this orbit only.
* Victor Lutfalla, [*The LLLR generalised Langton’s ant*](https://arxiv.org/pdf/2506.10482#page=5), Fig. 5 and §4, reports the simple period-52 highway from the 0-uniform start and describes a family of *r* traces of period 32*r* + 20 for L²ʳ⁺¹R, *r* ≥ 1. In both parities the corresponding longer-period formula is 16*k* + 4 in our notation.
* Tim McNamara’s [whole-configuration test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/) is the source of the rectangle criterion. His [archived data](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv) already record the positional clocks and successful 25-cell rectangles for the reflected rules *k* = 3 through 11 at sampled later starts. His first sampled success for each is at the recorded onset plus three periods. At their common phase, two moves before the next 20-cell start, the departure hull is 5 × 5. These samples do not test the first rectangle time. See the independent comparison below.
* The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L112) gives individual clocks and credits the Langton’s Ant Project, including [the second new row](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv#L182). Only *k* = 10 and 11 add classifications to our fixed survey ledger. The five exponents 3 through 7 already have proofs here. The spellings for *k* = 8 and 9 are absent from this survey and covered by the theorem.
* Earlier TurmiteLean work on a single right turn in **Lⁿ⁻²RL** uses a different blank phase. Its repeated-square technique is relevant. Rotating a cyclic word while keeping the background phase fixed can change the walk.

The contribution supported here is a **single machine-checked blank-start classification** including arbitrary lags, sharp thresholds, a minimum rectangle and an exact visit histogram. The literature and repository searches described in [the review](REVIEW6668.md) did not locate that combined result. This is a bounded search. We do not claim that nobody previously noticed these times.

## Which trace does the blank walk select?

The agreement goes beyond the period. Let *D*(*k*, *i*) denote the finite phase word in [Gajardo, Lutfalla and Rao, §4, Lemma 2](https://arxiv.org/pdf/2409.10124#page=9), written with *k* left turns. Their notation is *t*ᵣ,ᵢ when *k* = 2*r*. Their [harmonic construction](https://arxiv.org/pdf/2409.10124#page=10) uses the two complementary indices 1 and 2*r* − 1. Define the same expression for odd *k* as well.

The theorem [`SingleRight.trace`](SingleRight/Trace.lean) identifies the **complete sequence of pre-write phases** of the blank walk over the *p* moves starting at **24*k* + 11 + *np***, for every *n* ≥ 0. It is precisely

> *D*(*k*, *k* − 1) followed by *D*(*k*, 1).

Here `entry k` is the rectangle threshold 24*k* + 8 and the alignment is three moves later. The first word has length 4*k* + 10 and the second has length 12*k* − 6. For even *k*, this is the published harmonic trace with a cyclic change of starting point. With *y* positive northward, the example’s direction (−2, 2) becomes (−2, −2) after a quarter turn counterclockwise. For odd *k* the proof gives the explicit pair of phase words without needing a catalogue numbering. Equality here concerns what the ant reads. Unused parts of the starting tapes can differ.

To verify the transcription, [`piece`](SingleRight/Trace.lean) expands the three runs of four-turn cycles with lengths *k*, *k* − *i* and *k* − *i* − 1 in laps, interspersed with six individual readings. When *i* = *k* − 1 the third run is empty. Lean checks the two pieces against the primitive step function and transports their concatenation to every later block. Identifying our definition with the mathematical notation in the paper is a reading of the source, separate from the kernel proof.

## Why the one-move gaps persist

Let *A* = 24*k* + 6, *B* = *A* + 1 and *E* = *A* + 2. A [symbolic program](SingleRight/Program.lean) gives the following [checkpoints](SingleRight/Certificate.lean).

| Time | Head at that time | Head one period later | Consequence |
| --- | --- | --- | --- |
| *A* − 1 | (1, −2) | (−1, −2) | Wrong vertical displacement |
| *A* | (1, −1), north, phase *k* | (−1, −3), south, phase *k* − 3 | Positions agree after shifting. Right and left both send the ant east |
| *B* | (2, −1), east, phase *k* | (0, −3), east, phase *k* | Identical observations after shifting |
| *E* | (2, −2), south | (0, −4), south | The full rectangle works |

**Symbolic replay.** Put *u* = *k* − 3. Four successive left turns traverse a unit square and restore the pose. If the phase at each corner plus *n* is at most *k*, the walk can do *n* such laps, incrementing each corner *n* times. The proof of [`laps`](SingleRight/Squares.lean) includes *n* = 0. The [interpreter](SingleRight/Affine.lean) represents phases and repetition counts as *a* + *bu*. A right turn requires equality with *k* and resets to zero. The interpreter proves exact agreement with individual moves, including how often the path departs from any given subset. Two fixed lists of instructions reach *E* and then *E* + *p* in 80 + 24*u* and a further 52 + 16*u* moves. Lean checks the guards on coefficients once. Increasing *k* requires no larger certificate.

**Why the whole rectangle matters.** At *B* the head is at (2, −1). Two moves later it departs from (1, −2). Any axis-parallel rectangle containing both must include (1, −1), even though the block skips that cell. There the phase is 0. Its translate (−1, −3) at *B* + *p* has phase *k* − 2, which is positive. This violates overlap. At *E* the entire conflicting row is outside the departure box.

There are two independent ways to bound a competing lag. The [corner obstruction](Corner.lean) needs only a coarse lower bound. Projecting the drift on −*x* gives *p* ≤ 2*q*, so every eligible block starting at *B* contains both forcing departures. The shifted corner is inside the good panel at *E*. The mismatch therefore persists under the common translation used to compare certificates. [`any_rectangle`](SingleRight/Onsets.lean) rules out all earlier starts. This argument does not presume that *p* is least.

**Why no other lag helps.** Compare two translations after *pq* moves. The displacements satisfy *p v* = *q*(−2, −2). Hence *q* is a multiple of *p*/2. A later translation can be [pulled back](Corner/Tail.lean) to the known translating tail by advancing whole periods and cancelling. An odd multiple of *p*/2 would then require the displacement (−1, −1) after half a block at *E*. In fact the head goes from (2, −2) to (−1, −5). This rules out all odd multiples at once. The [all-lag proof](SingleRight/Lags.lean) uses the [turn-to-pose theorem](Corner/Turns.lean) for the relative turn sequence.

**Existence and size.** The [region argument](Corner/Region.lean) propagates tape agreement on a set closed under drift. It works for either sign of either component. Here *x* ≤ 2 and *y* ≤ −2 define such a region. At *E* its part outside the panel is blank. On any later block, a rectangle inside this region covering all departures suffices. In particular, [`tight_cover`](SingleRight/Rectangles.lean) works whenever the north and east edges are attained, as in the actual departure hull. A finite blank-start walk has only finitely many nonzero cells, so matching along an unwritten ray forces the exterior phases to vanish. For minimality at *E*, the first site forces the north and east edges. Departures at offsets 8*k* + 15 and 8*k* + 2 in the final block force the west and south edges. See [`contains_panel`](SingleRight/Rectangles.lean).

### Relation to McNamara’s four conditions

The [Lean predicate](Eleven/Rectangle.lean) requires positive lag, nonzero drift and coverage of all *q* departures. McNamara’s [archived checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) constructs the tight box of those departures. Lean permits larger panels as well.

| Archived test | Lean field | Interpretation |
| --- | --- | --- |
| (a) | `cell`, `heading` | End pose is the translated initial pose |
| (b) | `overlap` | The final tape at *z* + *v* equals the initial tape at *z* whenever both lie in the panel |
| (c) | `leading` | Initially blank at each panel site whose successor leaves the panel |
| (d) | `ahead` | Initially blank outside the panel on every forward translate of it |

In (d) the zeroth translate has no sites outside the panel. Lean quantifies over all natural copy indices. The implementation of `in_strip` uses a finite sentinel of 2⁶⁰, immaterial to the small comparisons here. A masked forward-ray certificate can exclude a corner. The lower bound concerns **full rectangles**.

## A second consequence for observational periods

Group departures modulo integer multiples of (−2, −2). The two residues of *x* must remain distinct on each line. The [visit theorem](SingleRight/Visits.lean) proves this histogram in **every** period block starting at or after *A*, by counting at *E* and sliding the block.

| *y* − *x* | −5 | −4 | −3 | −2 | −1 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Even *x* | *k* | 2*k* + 2 | 2*k* + 2 | 2*k* − 1 | *k* − 1 |
| Odd *x* | *k* | 2*k* + 2 | 2*k* + 2 | 2*k* − 1 | *k* − 1 |

These ten counts sum to *p*. The minimum is *k* − 1. Merging each pair on a line would give 2*k* − 2 and miss every alternative phase. Among nonzero phases *a* ≤ *k*, agreement with a fresh cell for *m* visits holds exactly when *a* + *m* ≤ *k*. Only phase 1 survives at the actual minimum.

The word is primitive because it contains just one R. The [Interop classification](SingleRight/Flexibility.lean) uses the histogram to establish the minimum visit count on late sites, while its path agreement requirement starts at time zero. **If we allow a different initial tape**, every positive multiple of *p* occurs as a least observational lag while preserving the entire position sequence, including the transient. Another valid tape preserves those positions without an observational highway. The alternative tapes may have infinite support. The blank trajectory itself has least observational lag *p*. The [general visit-count theorem](../../TurmiteInterop/VisitCount.lean) and the earlier work it builds on are credited in [NOTICE](../../NOTICE.md).

## Reuse and verification

From `studies/atlas-cohort`, run `lake build SingleRight`. Import the study module locally, or use the [pinned build instructions](../../docs/Verification.md). This module lives in the optional study.

```lean
import SingleRight
open AtlasFrontier AtlasFrontier.SingleRight

#check AtlasFrontier.SingleRight.trace

example (k : Nat) (hk : 3 ≤ k) : Clocks (rule k) k id := clocks k hk

example : Rectangle (rule 10) 248 164 (-2,-2) ⟨-2,-5,5,4⟩ :=
  (tight 10 (by decide) 0).1

example : Classified (band 11) TurmiteInterop.blank 271 180 10 true :=
  classified 11 (by decide)
```

Run `python3 -B verify_single_right.py --fresh` for the Lean replay, assumption checks and independent walks. Pass `--mcnamara /path/to/turmite-autoresearch` to compare the pinned original checker. It needs Git object `a9dfa4db41fd804621538207b652c955bd8db982`. We supplied 2,628 **new** starts on the reflected rules for *k* = 3 through 11, from 0 through *E* + *p* − 1 inclusive. For the checker’s downward row coordinate we negated *y*, keeping the reflected rule and its heading indices. All 1,584 earlier cases failed and all 1,044 later cases passed. The [viewer](single-right.html) simulates a bounded sample independently. Download it and open it in a browser.
