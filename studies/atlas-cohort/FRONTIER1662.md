# Atlas classifications through positional lag 1,662

[Lean census](Frontier1662.lean) · [One complete blank proof](ELEVEN.md) · [Million-move control](MEGA.md) · [Checkpoint comparison](CROSS.md) · [Review](REVIEW1662.md) · [Progress](PROGRESS.md) · [Previous 31](FRONTIER1296.md)

**All 24 additions are primitive and flexible on their prepared panels.** The frontier now covers 825 of 886 spellings, with 806 flexible and 19 rigid results. Their classifications from blank still require the specified entrances. A separate [proof from blank](ELEVEN.md) for `LLLLLLLLRRR` increases the unconditional total across the survey to 3,175.

## What flexibility means

Fix the rule, the initial pose and all positions of the prepared path. Write *p* for the least positive lag of translation. For every integer *d* ≥ 1 there is a tape with these positions and least observational lag *pd*. Another tape gives these positions and no observational highway. An observation includes the heading and the phase read. The witnesses can have infinite support. For any fixed tape the trajectory is deterministic.

The [proof](Frontier1662.lean) establishes both clauses of [`Flexible`](Frontier/Classification.lean#L13-L17). It applies to the complete blank path under [`Record.Hit`](Frontier/Record.lean). The [selector](generate_1662.py) takes every frontier spelling with 1,296 < *p* ≤ 1,662, regardless of the survey prediction. The 24 words all have length 16. Their lags start at 1,308 and their periods contain a total of 35,470 departures. The minimum number of visits is one in 21 cases and two in three cases. The 825-word census includes 357,574 period departures.

## When does each alternative phase first disagree?

For a starting phase *a* > 0 let *k* be the number of consecutive turns that match phase zero before the first difference. A site visited *m* times can use this phase precisely when *m* ≤ *k*. A rotation preserving the entire word would have no finite threshold. The [reusable check](Frontier1662/PhaseLimit.lean) requires both agreement at *k* and failure at *k* + 1. It uses the [earlier monotonicity lemma](Frontier1296/Threshold.lean) to conclude the equivalence at every visit count.

Lean [checks all 360 thresholds](Frontier1662/Residue.lean) for the 15 nonzero phases of each new word. A zero means that even the first turn differs.

| Matching turns *k* | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rule and phase pairs | 172 | 86 | 53 | 23 | 16 | 4 | 1 | 3 | 1 | 0 | 0 | 1 |

The unique match of length eleven occurs at phase 7 of `LRLRRLRLRLRRLRLR`, lag 1,384. The twelfth visit distinguishes the phases. The actual minimum for this walk is just one. The threshold describes a local sequence of turns and does not count alternative highways.

## How seven alternatives disappear

The spelling `LLLRLLRLLLLLLRRR` has lag 1,500 and drift (6, 6). The [worked example](Frontier1662/Residue.lean) counts departures by the full drift. Each diagonal has six possible classes, indexed by *x* modulo 6. Only occupied classes enter the minimum.

| Diagonal | 0 | 1 | 2 | 3 | 4 | 5 | Whole line |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| *y − x* = −903 | 3 | 0 | 2 | 3 | 0 | 2 | 10 |
| *y − x* = −883 | 0 | 3 | 0 | 3 | 0 | 3 | 9 |

The [exact minimum](Frontier1662/Batch01.lean) of two allows phases 1, 4, 7, 8, 9, 10 and 11. At least one alternative works through four visits. None survives the fifth. Replacing the full displacement classes by entire lines gives a [minimum of nine](Frontier1662/Compare01.lean) and would hide the flexibility.

Across the batch, the exact minima admit **178 pairs of spelling and positive offset**. Whole-line grouping leaves 110. All 13 increased minima remove options, and three remove every option. Across the 267 spellings in the last six batches, Lean counts 155 overestimates and 44 failed line tests. This is a diagnostic comparison. For each of these 24 words the [export check](verify_1662.py) matches all nine fields of the [original survey](../primitive-highways/survey/), including the outcome.

## Blank walks and entrance evidence

The [openings](Frontier1662/Seeds.lean) contain 21 direct proofs and three transfers. The Python audit identifies one donor from an earlier batch and two from this one. Each [walk](Frontier1662/Walk.lean) continues after 256 moves with 768 more, then 63 intervals of 1,024. This choice keeps the deposited proofs compact. The [cross-rule measurements](CROSS.md) compare the time and memory cost on three shorter walks, each of 16,384 moves in a 128 × 112 frame. The 24 new proofs use a 112 × 128 frame and were outside the timing experiment.

| Scope | Proved moves | Moves still needed to reach proposed clocks |
| --- | ---: | ---: |
| New 24 | 1,572,864 | 51,685,769,332 |
| [All 805 scheduled prefixes](Frontier1662/Schedule.lean) | 5,237,295 | 1,540,363,620,322 |

The schedule counts the [1,048,576-move control](MEGA.md) once. The [partition](Frontier1662/Coverage.lean) leaves the initial 20 frontier cases outside the schedule. Those 20 (one flexible and 19 rigid) are included in the 825 conditional results. The [continuation theorem](Frontier1662/Verified.lean) accepts the control’s compact endpoint. All benchmark runs overlap previous work.

The M5 numerical campaign simulated 51,687,342,196 moves. All poses and 112,550 ordered phase comparisons on 7,624 rays matched, covering 52,398 distinct sites summed across the 24 rules. See the [receipts](frontier1662-replay.csv). Lean checks [the finite cutoffs](Frontier1662/Windows.lean). The remaining proof must bound subsequent writes and establish the final pose and required phases.

## Reproduction

From the repository root with the pinned Lean toolchain, Python 3.10 or later and a C++17 compiler, run

```sh
cd studies/atlas-cohort
python3 -B verify_eleven.py
python3 -B verify_1662.py --replay
python3 -B verify_mega.py
python3 -B benchmark_cross.py
python3 -B verify_cross.py
python3 -B progress.py /tmp/atlas1662.csv --tracker /tmp/atlas1662-viewer
```

Use new output paths and open `Atlas-progress-1662.html`. The 24-row CSV lists `phase_limits` in order from phase 1 to phase 15. The [main verifier](verify_1662.py) checks recorded receipts by default. Use `--replay` for the shortest two entrances, `--all-replays` for all 24 or `--tapes DIRECTORY` for saved `RULE.tape` files. Add `--fresh` for a cumulative kernel replay. The [review record](REVIEW1662.md) identifies the runs performed here.

Import `Frontier1662.PhaseLimit` for the general threshold check, `Frontier1662` for panels, `Frontier1662.Verified` for the schedule and `Eleven.Rectangle` for rectangle propagation. These targets belong to the Atlas study. The root library has no dependency on this census.

## Provenance

The [manifest](frontier1662-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation proofs](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The adaptation changes the import and relocates two axiom diagnostics. The trajectories, propagation certificates and survey predictions predate this verification. Full displacement grouping follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). The [eleven-letter study](ELEVEN.md) credits McNamara’s rectangle test and sampled witness, and the Langton’s Ant Project for the earlier highway report. See [the general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
