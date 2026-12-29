# Atlas classifications through positional lag 3,048

[Lean census](Frontier3048.lean) · [Shared onset at 259](PAIR259.md) · [Long control](MEGA4.md) · [Incremental builds](INCREMENTAL.md) · [Review](REVIEW3048.md) · [Four priorities](PROGRESS.md) · [Preceding 19](FRONTIER2060.md)

**All 14 additions are primitive and flexible on their prepared panels.** Lean now classifies **858 of 886** frontier spellings conditional on entrance, 839 flexible and 19 rigid. The numerical replays reached all 858 proposed entrances. Each still needs an entrance proof from blank. The [two 11-letter rules](PAIR-ALL.md) add two unconditional results in a separate group.

## What the theorem says

The [selector](generate_3048.py) includes every frontier row with 2,060 < *p* ≤ 3,048. The actual lags run from 2,144 to 3,048. Thirteen words have length 16 and one has length 12. The periods account for 36,330 departures, bringing the [cumulative count](Frontier3048.lean) to 429,204. Every new rule has minimum late visit count one.

[Flexibility](Frontier/Classification.lean#L13-L17) fixes the word, initial pose and complete position sequence. With *p* the least positive translating lag, for each positive multiple of *p* there exists an initial tape realizing that least observational lag. Another compatible initial tape has no observational highway. These tapes can have infinite support. Each initial tape determines its own observations.

[`all_classified`](Frontier3048/Verified.lean) proves the results on prepared states and supplies the implication from the [entrance condition](Frontier/Record.lean) to the corresponding blank result. [Numerical receipts](frontier3048-replay.csv) test that condition separately.

## One visit or eighteen?

`LLRRRLRRLLRLLLLL` translates by (0, −14) after 2,548 moves. Two sites share a displacement class precisely when they lie in the same column and their vertical coordinates agree modulo 14. Within column *x* = 99, the departure counts are

| *y* mod 14 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Visits | 3 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 3 | 3 | 3 |

The minimum over occupied classes is **one**. Even the least populated whole column contains **18** departures. At one visit, starting phases 1, 5, 8, 9, 11, 12, 13, 14 and 15 produce the same first turn as phase zero. At 18 visits none does. [`Example.line_split` and `cutoff`](Frontier3048/Residue.lean) verify the counts, phase lists and a sharp threshold for arbitrary visit counts. At least one positive phase works exactly through **three visits**.

Across the 14 rules the exact test admits **119** positive starting phases. Whole lines retain 55. All ten overestimates remove alternatives and four lose every alternative. These four failures illustrate what happens when a coarser grouping is substituted in the test. The original survey agrees with the exact test for all 14. Across eight batches from lag 421 through 3,048 the line test overcounts 180 of 300 visit minima and fails in 51 cases.

For every nonzero phase, [the threshold theorem](Frontier1662/PhaseLimit.lean) counts the initial turns matching phase zero before the first disagreement. The [206 exact thresholds](Frontier3048/Residue.lean) have the following distribution. All 14 words admit a phase agreeing through three visits. At four visits, four words have none.

| Matching turns | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rule and phase pairs | 87 | 58 | 29 | 16 | 12 | 2 | 2 |

## What has been proved from blank

Each new [prefix](Frontier3048/Walk.lean) covers 262,144 moves. Thirteen [openings](Frontier3048/Seeds.lean) are direct. `LRLRLRRLRLRRRRLR` reuses the first 256 moves of `LRLRLRRLRLLLRRRR`. After those first 256 moves, each walk continues for 768 and then 255 intervals of 1,024. The common frame for the prefixes is [−72,104) × [−120,88), with four bits per site. The actual check at the proposed clock uses the larger [entry window](Frontier3048/Windows.lean) belonging to that row.

| Scope | Proved prefix moves | Remaining to proposed clocks |
| --- | ---: | ---: |
| New 14 | 3,670,016 | 41,314,822,090 |
| [All 838 scheduled prefixes](Frontier3048/Schedule.lean) | 14,543,407 | 1,614,371,588,611 |

The [partition](Frontier3048/Coverage.lean) separates the 838 scheduled rows from 20 earlier frontier cases. The [control](MEGA4.md) contributes only its longest proved endpoint. [`resume_plan`](Frontier3048/Schedule.lean#L70) requires the remaining suffix and a successful finite entrance check. The [compact endpoint](Frontier3048/Verified.lean) provides another starting representation of exactly the same control state.

## Reproduction

Run in `studies/atlas-cohort` with Lean 4.37.1 and Python 3.10 or later.

```sh
python3 -B verify_pair259.py
python3 -B verify_pair_all.py --fresh
python3 -B verify_twelve_all.py --fresh
python3 -B verify_mega4.py
python3 -B verify_3048.py --replay
python3 -B benchmark_incremental.py
python3 -B verify_incremental.py
```

The [main verifier](verify_3048.py) regenerates certificates and checks source hashes, declarations, checkpoints, phase lists, the schedule and stored numerical summaries. Choose `--replay` to simulate the two shortest entrances, `--all-replays` for all 41,318,492,106 moves or `--tapes DIRECTORY` to inspect saved `RULE.tape` files. Add `--fresh` for a fresh replay of the cumulative proof closure. The [review record](REVIEW3048.md) distinguishes the runs made here.

Use `import Frontier3048` for the classifications, `import Frontier3048.Residue` for the visit and phase analysis and `import Frontier3048.Verified` for the schedule. `PairAll` and `Corner` can be built separately. The root library does not import the studies.

## Tracker

Run `python3 -B progress.py /tmp/atlas3048.csv --tracker /tmp/atlas3048-viewer` with fresh paths. Open `Atlas-progress-3048.html` offline. Step between 258 and 259 to see the discrepant cell leave both departure boxes. The second slider compares the moving minimum at simultaneous period boundaries. The 14-case table opens the per-phase comparison, including the example with 18 visits per column. `Atlas-14-verified.csv` includes links to the pinned Atlas sources, numerical receipts and phase limits in order from phase 1.

## Provenance

The [manifest](frontier3048-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation proofs](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The adaptation changes the import and relocates two axiom diagnostics. The trajectories, propagation certificates and survey predictions predate this verification. Full displacement grouping follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). The [paired study](PAIR259.md) credits McNamara’s rectangle test and sampled witnesses, and the Langton’s Ant Project for the earlier highway reports. See [the general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
