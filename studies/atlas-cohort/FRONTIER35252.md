# Completing the 886 Atlas classifications through positional lag 35,252

[Lean census](Frontier35252.lean) · [Visit and phase counts](Frontier35252/Residue.lean) · [Spatial periods](Frontier35252/Patterns.lean) · [Prefix schedule](Frontier35252/Schedule.lean) · [Long control](MEGA40.md) · [Four priorities](PROGRESS.md) · [Previous batch](FRONTIER24504.md)

The final two records complete the [pinned frontier](frontier-words.txt). For **867 of the 886 prepared paths**, the same sequence of positions allows every positive multiple of the least positional lag as the least observational lag. Another choice of initial tape gives no observational highway. For the remaining **19**, every admissible tape giving the same path has the original least lag for observations as well. The rule and initial pose stay fixed throughout. The alternative tapes in the [classification theorem](Frontier/Classification.lean) may have infinite support.

Lean checks the 886 distinct primitive spellings, least lags, displacements and classifications for their supplied starting states. The [verifier](verify_35252.py) compares that roster against the survey inventory. For the **two new paths from blank**, the conclusions still require a proof that the ant reaches the specified entrance. Both have numerical evidence and formally proved initial segments.

## Two long paths with different line counts

| Rule | Least positional lag | Drift | Class minimum | Line minimum | Positive offsets retained by the line test |
| --- | ---: | ---: | ---: | ---: | ---: |
| `LRLLRLRRLLLLLRLL` | 33,136 | (66, −66) | 1 | 18 | 0 of 10 |
| `LLRLRLLRLLRLLLLL` | 35,252 | (26, −78) | 1 | 1 | 11 of 11 |

The [visit-count theorem](../../TurmiteInterop/VisitCount.lean) groups departures whose positions differ by an integer multiple of the **full displacement**. For drift (*w*, −*aw*) the keys are the line *s* = *ax* + *y* and the residue of *x* modulo *w*. Counting by line alone combines up to *w* different classes. The minimum over occupied lines can therefore be too large.

For each line, list the visit counts in residue order from 0 to *w* − 1, including zero for empty classes. The spatial period below is the least positive cyclic shift preserving this list. It measures symmetry across a line. The positional lag measures translation in time.

| Positional lag | Line coordinate | Lines inclusive | Spatial period |
| --- | --- | ---: | ---: |
| 33,136 | *x* + *y* | −130 to −119 | 6 |
| | | −118 | 66 |
| | | −117 to −66 | 22 |
| 35,252 | 3*x* + *y* | −1,562 to −1,557 | 1 |
| | | −1,556 to −1,448 | 26 |

At lag **33,136**, 204 of 3,681 occupied classes receive one visit each, across 27 lines. The line *x* + *y* = −66 has 18 visits. Each falls in a different class, at a residue congruent to 15, 16, 17, 18, 20 or 21 modulo 22. The six occupied positions repeat three times. At lag **35,252**, 17 of 2,620 occupied classes receive one visit each, across 13 lines. The line 3*x* + *y* = −1,450 has a single departure, at residue 25 modulo 26. See [`Split` and `Preserved`](Frontier35252/Patterns.lean) for support bounds, least rotations, counts and the two minimum rows.

A positive offset is available at *m* visits when the first *m* turns agree with the turns starting at that offset in the cyclic word. Both rules admit a positive offset exactly for *m* ≤ 4. At the true minimum of one visit their [offset sets](Frontier35252/Residue.lean) are

- **33,136** — 2, 3, 5, 8, 9, 10, 11, 12, 14, 15
- **35,252** — 1, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15

Counting by line loses every option for the first rule and preserves every option for the second. Across the 328 comparisons since lag 420, grouping by line raises 199 minima and removes all alternatives in 60 cases. An empty list under this coarser test cannot establish rigidity.

## The completed census

The two periods add 68,388 departures to the [cumulative roster](Frontier35252/Verified.lean). Each rule contributes one least positional period. The [`visit_census`](Frontier35252/Residue.lean) theorem gives the number of records at each minimum visit count.

| Outcome | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Departures |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Flexible | 618 | 186 | 49 | 10 | 2 | 1 | 0 | 1 | 668,168 |
| Rigid | 0 | 8 | 8 | 3 | 0 | 0 | 0 | 0 | 5,244 |
| Total | 618 | 194 | 57 | 13 | 2 | 1 | 0 | 1 | 673,412 |

The [`offset_census`](Frontier35252/Residue.lean) theorem counts **5,596 word–offset pairs** at those minima. Offsets range from 1 to one below the word length. The 19 words with no positive offset account for all rigid paths. Two words offer 13 choices each.

| Positive offsets | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Records | 19 | 28 | 45 | 53 | 77 | 74 | 117 | 155 | 129 | 104 | 62 | 12 | 9 | 2 |

## When a cyclic shift changes the outcome

A starting phase on a cell and a cyclic shift of the entire rule are different operations. For the second comparison we look up the **other literal spelling** in the same roster and use its own prepared path. Of all left shifts by 1 through one less than the word length, [`Cyclic.shift_counts`](Frontier35252/Cyclic.lean) finds 204 directed shifts whose result also occurs in the roster. [Every one changes the least positional lag](Frontier35252/Cyclic.lean). In 200 shifts both paths are flexible. The other four are the two pairs below, counted in both directions.

| Rigid spelling | Lag, drift, minimum | Shift left | Flexible spelling | Lag, drift, minimum | Available positive offsets |
| --- | --- | ---: | --- | --- | --- |
| `LLLRLLRLRLRR` | 368, (−2, 2), 3 | 4 | `LLRLRLRRLLLR` | 260, (2, −2), 2 | 8, 9 |
| `LLLRLRRLLRRLRRLR` | 272, (2, 2), 3 | 1 | `LLRLRRLLRRLRRLRL` | 164, (−2, −2), 1 | 1, 3, 6, 7, 10, 13, 15 |

[`Cyclic.mixed_iff`](Frontier35252/Cyclic.lean) characterizes all shifts from a rigid to a flexible entry. The two spellings with 13 positive offsets also form a pair. Shifting `LLLLLLLRLLLLLLRL` left twice gives `LLLLLRLLLLLLRLLL`, with lag changing from 1,276 to 9,324. Both are flexible.

These comparisons explain why the census retains the literal starting phase. Each certificate fixes a particular entrance state. The results do not assert that cyclically relabelling all colours of a given trajectory changes its dynamics, or that a change of initial phase has the same effect outside this roster.

## What is proved from blank

The [opening proofs](Frontier35252/Seeds.lean) run 256 moves. The [prefix proofs](Frontier35252/Walk.lean) continue in [−136, 88) × [−72, 88), joining full states at move 1,024 and every multiple of 1,024 thereafter. A separate walk using direction vectors and unreduced visit counts compares all 1,026 checkpoint poses and tapes with Lean.

| Rule | Proposed entrance | Prefix proved | Remaining moves |
| --- | ---: | ---: | ---: |
| `LRLLRLRRLLLLLRLL` | 1,418,881,686 | 524,288 | 1,418,357,398 |
| `LLRLRLLRLLRLLLLL` | 1,084,471,604 | 524,288 | 1,083,947,316 |

The [numerical replays](frontier35252-replay.csv) match both entrances after 2,503,353,290 moves in total. They check 7,299 rays with 25,411 comparisons at 22,479 sites counted separately by spelling. An intentionally altered phase at a marked site fails each test. The [finite check](Frontier35252/Windows.lean) and [resumption theorem](Frontier35252/Schedule.lean) specify the remaining Lean obligations. No claim of earliest entrance is needed.

The two prefixes add 1,048,576 moves. Extending the [long control](MEGA40.md) to 41,943,040 adds 8,388,608 more. Counting the control once, this [schedule](Frontier35252/Schedule.lean) covers **70,642,223 moves across 866 records**. The sum of the suffix lengths in this schedule is 1,675,253,562,390. These figures describe the listed checkpoints and do not deduct any separate blank proofs. The [partition theorem](Frontier35252/Coverage.lean) accounts separately for the first twenty records.

## Checking the counts and reusing the proof

[`Histogram.exact_count`](Frontier35252/Histogram.lean) proves that each digit of a packed natural number gives the exact frequency of the corresponding index when the total length fits in a digit. Here each digit is 16 bits. Every occupied key must fit within the proposed table and round-trip through its index. Lean checks both the line and class counts on [blocks of up to 4,096 moves](Frontier35252/Profiles.lean) between existing Atlas snapshots. [`Histogram.join`](Frontier35252/Chunks.lean) combines these counts by addition and checks the continuity of the path. The length bound applies to the **whole period**, ruling out carries between digits even across block boundaries. [`Table.count_eq`](Frontier35252/Rotations.lean) recovers the multiplicity of any requested key.

From `studies/atlas-cohort`, use Lean 4.37.1, Python 3.10 or later and a C++17 compiler for numerical replay.

```sh
python3 -B verify_mega40.py
python3 -B verify_35252.py --replay
```

The [verifier](verify_35252.py) checks source hashes, regenerates certificates, audits axioms and compares Lean exports against the pinned survey, visit data, offset sets, checkpoints and entrances. Substitute `--tapes DIR` for saved `RULE.tape` files. Add `--workers 2` for concurrent checkpoint checks or `--fresh` for kernel replay of the cumulative proof closure.

Import `Frontier35252` for classifications, `Frontier35252.Residue` for visit and phase counts, `Frontier35252.Cyclic` for rotations, or `Frontier35252.Verified` for the schedule and continuations. These statements use the namespace `AtlasFrontier.Short.Through35252`. The packed-count lemmas live in `AtlasFrontier.Histogram`.

## Provenance

The [manifest](frontier35252-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The local adaptations change one import and move two axiom checks into the verifier. The trajectories, propagation proofs and survey predictions predate this batch. The grouping by full displacement follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). See the [general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
