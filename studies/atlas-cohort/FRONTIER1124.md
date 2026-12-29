# Atlas classifications through positional lag 1,124

[Lean results](Frontier1124.lean) · [Frequency proofs and timings](FREQUENT.md) · [Long control](QUAD.md) · [Review](REVIEW1124.md) · [Four priorities](PROGRESS.md) · [Earlier 45](FRONTIER876.md)

**All 35 additional rules are primitive and flexible on their prepared panels.** Lean now classifies 770 distinct frontier spellings, 751 flexible and 19 rigid. The new rules each have a proof of the first 16,384 moves from blank. All 35 proposed entrances matched in a separate numerical replay. Proving the remaining moves to those entrances is still open.

## What is proved

Fix a rule, the initial pose and the entire position sequence of its prepared walk. Let *p* be the least positive lag for eventual translation. For every positive integer *d*, a valid choice of initial cell phases produces those positions with least observational lag *pd*. A further choice produces the same positions with no observational highway. Observations include heading and the phase read. These witnesses may have infinite support. Each fixed starting tape, including blank, has a unique evolution.

For every record, [`classified`](Frontier1124.lean) proves the least lag, the translation, the exact minimum visit count and this flexible alternative on the prepared panel. The same result for the entire blank path has the additional hypothesis [`Record.Hit`](Frontier/Record.lean) at the stated clock. See [the definition](Frontier/Classification.lean) and [the general argument](../primitive-highways/Note.md).

The [selector](generate_1124.py) uses the interval 876 < *p* ≤ 1,124, without filtering by predicted outcome. It gives four words of length 12 and 31 of length 16. The observed lags range from 890 to 1,124. The 35 period blocks contain 35,674 departures. Lean proves visit minima of one for 25 words, two for seven and three for three. The cumulative roster contains 286,038 period departures. Coverage of the pinned external inventory is checked computationally.

## Why a single line can contain several classes

For `LLLLRLLLLLRLLLRR`, the lag is 1,108 and the displacement is (−4, 4). Translation preserves both *x + y* and the residue of *x* modulo four. On *x + y = 296*, the [exact calculation](Frontier1124/Residue.lean) gives the following counts.

| Representative | (0, 296) | (1, 295) | (2, 294) | (3, 293) |
| --- | ---: | ---: | ---: | ---: |
| Departures | 4 | 2 | 4 | 0 |

Only occupied classes enter the minimum. The second class gives two, the minimum over the whole block. Grouping by the perpendicular determinant alone combines all ten departures on this line and gives a [minimum of ten over the block](Frontier1124/Compare01.lean#L24-L26). The [comparison record](Frontier876/Lines.lean) requires a proof of that minimum. Offset one agrees with phase zero for two turns. No nonzero offset agrees for ten. The coarser calculation would therefore miss flexibility.

The [comparison](Frontier1124/Residue.lean) checks a deliberate simplification of the [full drift key](../../TurmiteInterop/VisitCount.lean). It inflates the minimum in 24 of the 35 cases and makes the rotation test fail in 13. Over the last four batches, the corresponding totals are 130 and 36 out of 212. These are failures of the simplified test. The original survey predictions agree with the exact calculation.

## From blank to the entrance

The [opening proofs](Frontier1124/Seeds.lean) check 30 openings directly and transfer five by agreement on the phases used. Each [continuation](Frontier1124/Walk.lean) checks 63 further intervals of 256 moves on [−56, 40) × [−40, 56). A [second proof](FREQUENT.md#one-word-at-two-horizons) reaches the same full state for the lag-1,112 rule using 68 translated blocks.

| Scope | Proved moves from blank | Moves still required |
| --- | ---: | ---: |
| 35 new prefixes | 573,440 | 58,698,172,023 |
| All 750 scheduled prefixes, including the 35 | 1,862,191 | 1,432,510,419,406 |

The [schedule](Frontier1124/Schedule.lean) replaces four shorter prefixes using the benchmark witnesses and one using the [262,144-move control](QUAD.md). Its [partition](Frontier1124/Coverage.lean) leaves the original 20 frontier records outside the schedule. Each spelling contributes at most one prefix.

Across 58,698,745,463 numerical moves, all [35 receipts](frontier1124-replay.csv) matched the expected poses and phases. There were 217,292 ordered phase comparisons along 8,496 rays, with 90,051 distinct sites summed across rules. Lean checks the [finite ray cutoffs](Frontier1124/Windows.lean). To finish a blank proof using `resume_plan`, one must still bound the writes in the remaining walk and verify the final pose and required phases. The numerical receipts cannot discharge these hypotheses.

## Reproduction

From the repository root with the pinned Lean toolchain, Python 3.10 or later and a C++17 compiler, run

```sh
cd studies/atlas-cohort
python3 -B verify_1124.py --replay
python3 -B verify_quad.py
python3 -B benchmark_frequent.py
python3 -B benchmark_long.py
python3 -B progress.py /tmp/atlas1124.csv --tracker /tmp/atlas1124-viewer
```

Choose fresh output paths for the ledger and viewer. Open `Atlas-progress-1124.html` locally to compare traces or change the frequency cutoff. The viewer directory also contains the annotated 35-row table and the 68-use log. See [the benchmark](FREQUENT.md#reproduction) for the six-rule log.

The [verifier](verify_1124.py) regenerates certificates, builds the Lean study, audits declarations and compares the exports. With no numerical flag it validates the saved summaries. The `--replay` option simulates the two shortest new entrances. Substitute `--all-replays` to simulate all 35, or `--tapes DIRECTORY` for saved `RULE.tape` outputs. Add `--fresh` for a complete kernel replay of `Frontier1124.Verified` and its imports. The [review record](REVIEW1124.md) describes the checks performed here.

For a smaller import in this study, build `Frontier1124` for the panel results, `Frontier1124.Samples` for the frequency witnesses or `Quad` for the control. The aggregate proof imports all earlier prefix batches. The main interoperability library has no dependency on the Atlas census.

## Provenance

The [manifest](frontier1124-sources.csv) pins Liam Welsh’s 35 MIT-licensed [Atlas certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The adaptation changes the propagation import and placement of two axiom diagnostics. These trajectories and their propagation certificates were already known. The survey predicted all 35 outcomes. Grouping visits by the full displacement follows Atharva Jillhewar’s displacement classes and Tim McNamara’s multicolour treatment. This extension verifies the classifications, the diagnostic comparison, partial blank walks and the frequency witnesses in Lean. See [the note](../primitive-highways/Note.md), [survey attribution and data terms](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
