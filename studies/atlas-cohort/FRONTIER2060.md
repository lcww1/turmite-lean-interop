# Atlas classifications through positional lag 2,060

[Lean census](Frontier2060.lean) · [Four onset times](TWELVE.md) · [Any positive lag](TWELVE-ALL.md) · [Long control](MEGA2.md) · [Sharing across modules](MODULES.md) · [Review](REVIEW2060.md) · [Progress](PROGRESS.md) · [Previous 24](FRONTIER1662.md)

**All 19 additions are primitive and flexible on their prepared panels.** This brings frontier coverage to **844 of 886 spellings**, with 825 flexible and 19 rigid classifications. All 844 still need formal proofs of entrance from blank. The separate [twelve-letter proof from blank](TWELVE.md) brings the unconditional survey total to 3,176.

## What Lean establishes

The [selector](generate_2060.py) takes all frontier rows with 1,662 < *p* ≤ 2,060, independently of predicted outcome. Their lags range from 1,684 to 2,060. Eighteen rules have length 16 and one has length 12. The new periods contain 35,300 departures. The [cumulative roster](Frontier2060.lean) now contains 392,874. For the new cases, the smallest occupied visit count is one in 17 cases, two in one case and three in one case.

[Flexibility](Frontier/Classification.lean#L13-L17) fixes the word, initial pose and entire position sequence. If the least positive translating lag is *p*, then every positive multiple of *p* is the least observational lag on some compatible initial tape. Another compatible tape has no observational highway. Such tapes may have infinite support. This quantifies over different initial tapes. The given blank tape has a unique walk.

[`all_classified`](Frontier2060/Verified.lean) proves the classification from each prepared state. It also gives the classification from blank under the corresponding [entrance premise](Frontier/Record.lean). A [numerical match](frontier2060-replay.csv) leaves that premise open.

## A fourth visit eliminates all three alternatives

The rule `LLLRLLRRLRLLRLLL` has period 1,776 and drift (6, −6). Consider the departures within its verified period. Shifting by integer multiples of the drift preserves both *x + y* and the residue of *x* modulo 6. The line alone loses the second condition.

| Line | 0 | 1 | 2 | 3 | 4 | 5 | Line total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| *x + y* = 708 | 0 | 3 | 0 | 3 | 0 | 3 | 9 |
| *x + y* = 742 | 3 | 0 | 3 | 0 | 3 | 0 | 9 |

The [minimum over occupied classes](Frontier2060/Batch01.lean) is three. Phases **13, 14 and 15** all match the initial LLL, wrapping into the start of the word as needed. Each then gives L while phase zero gives R on the fourth visit. This is the only new case at the last viable visit count. The [whole-line minimum](Frontier2060/Compare01.lean) is nine and would miss every alternative. [`Example.line_split`, `critical` and `cutoff`](Frontier2060/Residue.lean) prove these statements, including the cutoff for arbitrary visit counts.

For each nonzero phase, let *k* be the number of consecutive turns matching phase zero before the first difference. The [general theorem](Frontier1662/PhaseLimit.lean) and the [new checks](Frontier2060/Residue.lean) establish that a request for *m* matching visits succeeds exactly when *m* ≤ *k*. The 281 checked pairs have the following distribution.

| *k* | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Pairs of rule and phase | 124 | 61 | 62 | 15 | 12 | 4 | 3 |

At their actual minima the 19 rules allow **148** positive phase choices in total. Replacing the displacement classes by whole lines leaves **71**. Every one of the 15 overestimates loses choices, and three rules lose all alternatives. Across the last seven batches, 170 of 286 minima are overestimated and 47 line tests fail. This diagnostic deliberately changes the grouping. The original survey agrees with the exact test on all nine fields for each new spelling.

## Blank prefixes and entry windows

Each [verified prefix](Frontier2060/Walk.lean) starts with 256 moves, continues for 768 and then takes 127 intervals of 1,024 moves. Seventeen openings are direct and [two reuse earlier proofs](Frontier2060/Seeds.lean). The 131,072-move horizon doubles the preceding batch’s horizon. The 1,024 spacing keeps the number of checkpoints manageable. The [separate benchmark](MODULES.md) compares sharing at spacing 512 on a control segment.

| Scope | Proved moves | Moves remaining to the proposed clocks |
| --- | ---: | ---: |
| New 19 | 2,490,368 | 32,696,291,927 |
| [All 824 scheduled prefixes](Frontier2060/Schedule.lean) | 8,776,239 | 1,573,058,863,673 |

The [partition](Frontier2060/Coverage.lean) leaves the initial 20 frontier cases outside the prefix schedule. The [control](MEGA2.md) contributes its longest endpoint once. Extending it and adding these 19 prefixes increases certified coverage by 3,538,944 moves. The remaining total grows because the schedule now includes 19 more entrance clocks.

Complete numerical simulations covered **32,698,782,295** moves. All poses and 109,703 ordered phase comparisons on 6,901 rays matched. There are 59,335 distinct compared sites summed over the 19 rules. Lean checks [finite cutoffs](Frontier2060/Windows.lean) for the forward rays. To resume a prefix, the window must also cover its entire 144 × 160 frame. For `LLRRLRRRLRLLLLLL`, the numerical write bounds alone miss part of that frame. The [generator](generate_2060.py) and [independent check](verify_frontier.py) take the union with the frame and the prepared panel. Beyond the write bounds the numerical tape is blank. This padding provides no assumption about a future formal walk. [`resume_plan`](Frontier2060/Schedule.lean) still requires a proved bounded suffix and a successful entrance check.

## Reproduction

Run in `studies/atlas-cohort` with the pinned Lean toolchain and Python 3.10 or newer.

```sh
python3 -B verify_twelve.py
python3 -B verify_twelve_all.py --fresh
python3 -B verify_mega2.py
python3 -B verify_2060.py --replay
python3 -B benchmark_modules.py
python3 -B verify_modules.py
```

The [main verifier](verify_2060.py) checks the manifests and stored summaries by default. `--replay` simulates the two shortest entrances, `--all-replays` simulates all 19 and `--tapes DIRECTORY` audits saved `RULE.tape` outputs. Add `--fresh` for the cumulative proof closure. See the [review record](REVIEW2060.md) for the checks performed on this batch.

Import `Frontier2060` for the panels, `Frontier2060.Residue` for the visit analysis or `Frontier2060.Verified` for the full schedule. The independent `TwelveAll` target imports the blank example and the general onset and rectangle proofs. All are study targets. The root library remains independent of the census.

## Tracker

Run `python3 -B progress.py /tmp/atlas2060.csv --tracker /tmp/atlas2060-viewer` in the study with new output paths. Open `Atlas-progress-2060.html` locally. The slider compares moves 161 through 223 with their translates. Gold cells are unequal phases in the two displayed boxes. The complete Lean proof also checks the cells ahead. Select a rule to inspect its phase alternatives. `Atlas-19-verified.csv` includes phase limits in order from phase 1 up to the word length minus one and links to the pinned Atlas sources.

## Provenance

The [manifest](frontier2060-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation proofs](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The adaptation changes the import and relocates two axiom diagnostics. The trajectories, propagation certificates and survey predictions predate this verification. Full displacement grouping follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). The [twelve-letter study](TWELVE.md) credits McNamara’s rectangle test and sampled witness, and the Langton’s Ant Project for the earlier highway report. See [the general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
