# Atlas classifications through positional lag 12,396

[Lean census](Frontier12396.lean) · [Visit counts](Frontier12396/Residue.lean) · [Proof schedule](Frontier12396/Schedule.lean) · [Long control](MEGA24.md) · [Four priorities](PROGRESS.md) · [Previous batch](FRONTIER6668.md)

Lean proves that **all six new rules are primitive and flexible** on their prepared panels. Each blank walk now has a verified prefix of **524,288 moves**. All six numerical replays match the proposed entrances. The classifications from blank remain conditional on reaching those entrances.

The [selection](generate_12396.py) includes every frontier record with 6,668 < *p* ≤ 12,396 in the pinned survey. The new periods contain 54,346 departures. Across the [882 of 886 frontier records](Frontier12396/Verified.lean) now covered, there are 558,424 departures, 863 flexible rules and 19 rigid rules.

[Flexibility](Frontier/Classification.lean) fixes the rule, starting pose and entire position sequence. For every positive multiple of the least positional period, an initial tape realizes that multiple as the least observational period. Another tape gives no observational highway. The alternative tapes can have infinite support.

## Four singleton classes on two busy lines

For `LLRLRLLLLRLRRLRR`, the ant moves by (−26, −26) after 8,148 departures. Each displacement class has a representative with 0 ≤ *x* < 26. Grouping departures only by the line *y* − *x* loses the residue of *x* modulo 26.

The line with fewest departures has four. **Every class visited exactly once lies on a line with at least 318 departures.** Restricting the search to lightly visited lines would miss every minimizing class.

| Line *y* − *x* | Departures on the line | All singleton representatives on the line |
| ---: | ---: | --- |
| −135 | 320 | (8, −127), (21, −114) |
| −136 | 318 | (9, −127), (22, −114) |

The proof reuses [`Frequency.sound`](Frontier6668/Frequency.lean) with threshold two. After removing the four listed keys the remaining occupied classes all have at least two departures. Checking the count at each listed key proves [`Hidden.rare_iff`](Frontier12396/Residue.lean#L145-L169) in both directions. The same file proves the line populations and the sharp bound in `Hidden.hidden`. The exact minimum admits offsets 1, 3, 5, 6, 7, 8, 10 and 13. The line minimum admits only 7.

## Twenty-four residues on one line

For `LLLLLLLRRRRRRRRR`, the drift is (24, 24). The line *y* − *x* = 9 has 24 departures, one at every residue modulo 24. [`Example.line_split`](Frontier12396/Residue.lean#L103-L113) proves this directly. A single visit allows offsets 1 through 6. [`Example.cutoff`](Frontier12396/Residue.lean#L115-L116) proves that an alternative exists exactly up to six visits. Using the whole-line minimum of 24 discards every alternative.

| Rule | Least positional period | Drift | Minimum visits, exact / line | Alternative phases, exact / line |
| --- | ---: | ---: | ---: | ---: |
| `LLLLLRRRLLRRLLRL` | 6,848 | (16, −16) | 1 / 4 | 9 / 2 |
| `LLRLRLLLLRLRRLRR` | 8,148 | (−26, −26) | 1 / 4 | 8 / 1 |
| `LLRLLLRLRLRLLLRR` | 8,218 | (19, 13) | 1 / 1 | 9 / 9 |
| `LLLLLRLLLLLLRLLL` | 9,324 | (16, 16) | 1 / 5 | 13 / 5 |
| `LRLRLRLRRLLLRRLL` | 9,412 | (−28, 20) | 1 / 1 | 8 / 8 |
| `LLLLLLLRRRRRRRRR` | 12,396 | (24, 24) | 1 / 24 | 6 / 0 |

There are **53** pairs of a spelling and a positive alternative phase under exact grouping and **25** under line grouping. Across 324 records compared after lag 420, whole-line grouping raises 197 minima and erases every alternative in 58 records. An empty list under that approximation cannot establish rigidity.

For all 90 positive offsets, [`all_visits`](Frontier12396/Residue.lean#L83-L95) characterizes agreement for an arbitrary number of visits by the initial run of matching turns. The longest run is twelve, attained at offset seven of `LLLLLRLLLLLLRLLL`.

| Matching turns | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7–11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Offsets | 37 | 20 | 12 | 5 | 6 | 7 | 2 | 0 | 1 |

## What is proved from blank

Two [openings](Frontier12396/Seeds.lean) reuse the first 256 moves of earlier proofs. The remaining four start directly. The [walk](Frontier12396/Walk.lean) continues in the frame [−120, 200) × [−104, 120), joining full states at move 1,024 and each subsequent multiple of 1,024. An independent replay using direction vectors and unreduced visit counts checks the pose and tape at all 3,078 checkpoints in Lean.

The six prefixes add **3,145,728 moves** and leave 10,293,407,581 to their proposed entrances. Extending the [control](MEGA24.md) from 16,777,216 to 25,165,824 adds 8,388,608 moves. The [schedule](Frontier12396/Schedule.lean) counts that walk once. Its 862 records now cover **51,767,855 moves**, leaving 1,669,640,457,279. The [partition](Frontier12396/Coverage.lean) accounts separately for the twenty earlier records outside the schedule.

The [numerical replays](frontier12396-replay.csv) ran all 10,296,553,309 moves to the six proposed entrances. They checked 6,780 rays with 37,050 comparisons at 25,688 sites counted separately by spelling. Changing a marked phase caused every entrance test to reject its corrupted input. [`resume_plan`](Frontier12396/Schedule.lean) states the remaining suffix and entrance check required for a proof from blank.

## Reproduction

Use Lean 4.37.1, Python 3.10 or later and a C++17 compiler for numerical replay. From `studies/atlas-cohort`, run

```sh
python3 -B verify_mega24.py
python3 -B verify_12396.py --replay
```

The [verifier](verify_12396.py) checks the source hashes, regenerates certificates, audits axioms and compares the Lean exports against the survey, checkpoint replay and entrance receipts. `--replay` runs the two shortest new walks. Substitute `--all-replays` for all six, or `--tapes DIR` for saved `RULE.tape` files. Use `--workers 3` for three concurrent checkpoint checks and `--fresh` for kernel replay of the cumulative proof closure.

Import `Frontier12396` for the classifications, `Frontier12396.Residue` for the phase comparisons and singleton proofs, or `Frontier12396.Verified` for the schedule and continuation theorems.

To explore the six records offline, run `python3 -B progress.py /tmp/atlas12396.csv --tracker /tmp/atlas12396-viewer` with fresh paths. Open `Atlas-progress-12396.html` in the viewer directory to inspect each phase. The same directory contains `Atlas-6-verified.csv` with the source hashes and replay receipts.

## Provenance

The [manifest](frontier12396-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The local adaptations change one import and move two axiom checks into the verifier. The trajectories, propagation proofs and survey predictions predate this batch. The grouping by full displacement follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). See the [general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
