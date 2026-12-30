# Atlas classifications through positional lag 24,504

[Lean census](Frontier24504.lean) · [Visit counts](Frontier24504/Residue.lean) · [Prefix schedule](Frontier24504/Schedule.lean) · [Long control](MEGA32.md) · [Four priorities](PROGRESS.md) · [Previous batch](FRONTIER12396.md)

For `LLLLRLLLRRLRLLRR`, grouping departures by line hides **all nine alternative phases**. For `LLLRRRLLRRRLLLRR` the same test preserves all seven. The contrast illustrates why the [visit-count theorem](../../TurmiteInterop/VisitCount.lean) uses the full displacement vector.

| Rule | Least positional lag | Drift | Minimum visits per occupied class | Minimum visits per occupied line | Positive offsets retained by the line test |
| --- | ---: | ---: | ---: | ---: | ---: |
| `LLLRRRLLRRRLLLRR` | 22,096 | (30, −30) | 1 | 1 | 7 of 7 |
| `LLLLRLLLRRLRLLRR` | 24,504 | (−12, 12) | 1 | 24 | 0 of 9 |

Lean proves that both rules are primitive and their prepared paths are [flexible](Frontier/Classification.lean). Holding the rule, initial pose and entire position sequence fixed, one can choose an initial tape for each positive multiple of the least positional lag to make it the least observational lag. A further choice gives no observational highway. These alternative tapes may have infinite support.

The [selection](generate_24504.py) covers every frontier record with 12,396 < *p* ≤ 24,504 in the pinned survey. The two periods contribute 46,600 departures. The [cumulative roster](Frontier24504/Verified.lean) now includes 884 of 886 frontier records, 865 flexible and 19 rigid, with 605,024 period departures. The two remaining lags are 33,136 and 35,252. All these roster counts concern prepared paths. The two new classifications from blank still require a proof of entrance.

## Why nine offsets disappear

A displacement class comprises sites differing by an integer multiple of the drift. With drift (−12, 12), the sum *x* + *y* identifies a line. Specifying *x* modulo 12 further identifies a displacement class on that line. The [Lean proof](Frontier24504/Profiles.lean) counts one period of departures from the prepared state, using representatives with 0 ≤ *x* < 12.

| *x* + *y* | Visits by residue, in order from 0 through 11 | Total |
| ---: | --- | ---: |
| −292 | 1, 4, 1, 4, 1, 4, 1, 4, 1, 4, 1, 4 | 30 |
| −462 | 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0 | 24 |

Every singleton occurs on the **30-visit line**, at one of its six even residues. [`Split.singleton_iff`](Frontier24504/Singletons.lean) uses [`Frequency.sound`](Frontier6668/Frequency.lean) to exclude every other singleton and checks all six witnesses. The proof divides the remaining keys into four groups by representative *x* and sorts each group separately. Equal keys stay together, so their counts are preserved. [`Split.line_profile`](Frontier24504/Profiles.lean) proves that restricting the list to a single line preserves every count on that line. `Split.two_lines` uses this reduction to establish both distributions. Zero records an unvisited class, so the occupied classes on the 24-visit line each receive four visits.

An offset is available at *m* visits if the cyclic turn sequence starting there matches the original first *m* turns. One visit permits offsets **1, 2, 3, 5, 6, 7, 10, 12, 13**. By `Split.cutoff` a positive offset exists exactly when *m* ≤ 3. Replacing the true minimum of one by the line minimum of 24 discards every option. Such an empty list cannot establish rigidity.

At lag 22,096 the drift spans **30** lattice intervals along a diagonal. Here the line *x* + *y* = −1,260 has just [one departure](Frontier24504/Compare01.lean). `Preserved.minima` gives the same seven offsets under either grouping, **1, 2, 6, 7, 11, 12, 13**. Across the 326 comparisons since lag 420, counting by line raises 198 minima and erases all positive offsets for 59 rules.

For all 30 positive offsets across the two spellings, `all_visits` proves agreement for arbitrary *m* exactly up to the first mismatch. The lengths of these initial matches are distributed as follows.

| Matching turns | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Offsets | 14 | 7 | 6 | 2 | 0 | 1 |

## What is proved from blank

Both [openings](Frontier24504/Seeds.lean) start from blank and run for 256 moves. The [prefix proofs](Frontier24504/Walk.lean) then use the square [−88, 72) × [−88, 72). They join full states at move 1,024 and every subsequent multiple of 1,024 through **524,288**. A separate walk with direction vectors and unreduced counts checks all 1,026 checkpoint tapes and poses against Lean.

| Rule | Proposed entrance | Prefix proved | Remaining moves |
| --- | ---: | ---: | ---: |
| `LLLRRRLLRRRLLLRR` | 2,518,647,966 | 524,288 | 2,518,123,678 |
| `LLLLRLLLRRLRLLRR` | 609,978,223 | 524,288 | 609,453,935 |

The [numerical replays](frontier24504-replay.csv) matched both entrances after 3,128,626,189 moves in total. They checked 7,422 rays with 28,005 comparisons at 13,824 sites counted separately by spelling. Each test rejected an altered phase at a marked site. The [resumption theorem](Frontier24504/Schedule.lean) specifies the remaining Lean obligation for each suffix and entrance.

The two prefixes add 1,048,576 moves. Extending the [long control](MEGA32.md) to 33,554,432 adds 8,388,608 more. The [schedule](Frontier24504/Schedule.lean) counts that control once, covering **61,205,039 moves across 864 records**, with 1,672,759,646,284 moves remaining. The [partition](Frontier24504/Coverage.lean) accounts separately for twenty earlier records outside the schedule.

## Reproduction

Use Lean 4.37.1, Python 3.10 or later and a C++17 compiler for numerical replay. From `studies/atlas-cohort`, run

```sh
python3 -B verify_mega32.py
python3 -B verify_24504.py --replay
```

The [verifier](verify_24504.py) checks source hashes, regenerates certificates, audits axioms and compares the Lean exports with the pinned survey, offset and visit computations, checkpoint replays and entrance receipts. `--replay` runs both blank walks. Substitute `--tapes DIR` for saved `RULE.tape` files. Add `--workers 2` for concurrent checkpoint checks or `--fresh` to replay the cumulative proof closure in the kernel.

Import `Frontier24504` for the classifications, `Frontier24504.Residue` for the phase and singleton proofs, or `Frontier24504.Verified` for the schedule and continuation theorems. All use the namespace `AtlasFrontier.Short.Through24504`.

## Provenance

The [manifest](frontier24504-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The local adaptations change one import and move two axiom checks into the verifier. The trajectories, propagation proofs and survey predictions predate this batch. The grouping by full displacement follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). See the [general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
