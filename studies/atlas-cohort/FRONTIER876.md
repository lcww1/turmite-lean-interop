# Atlas frontier classifications through positional lag 876

[Lean results](Frontier876.lean) · [Interval reuse and long control](INTERVALS.md) · [Review](REVIEW876.md) · [Four priorities](PROGRESS.md) · [Earlier 55](FRONTIER726.md)

**All 45 additions are primitive and flexible on their prepared panels.** The cumulative result covers 735 of 886 frontier spellings, with 716 flexible and 19 rigid. For each new word Lean proves 8,192 moves from blank. All 45 numerical walks match the proposed entrances. The remaining walks from these prefixes to the entrances still need proofs.

## What flexibility means

Fix the entire position sequence starting from a prepared panel. Write *p* for its least positive translating lag. For every positive integer *d*, some initial tape gives exactly those positions and least observational lag *pd*. Another gives the same positions and no observational highway. Observations include heading and phase read. The witnesses can have infinite support. This changes the starting tape. The evolution from any one fixed blank tape is deterministic.

In [`classified`](Frontier876.lean), the prepared conclusion is unconditional. The conclusion about the trajectory from blank requires [`Record.Hit`](Frontier/Record.lean) at the stated clock. Lean checks all finite [ray cutoffs](Frontier876/Windows.lean) and reduces the entrance to a finite comparison under a bound on writes. [`resume_plan`](Frontier876/Schedule.lean) allows that comparison to be proved by continuing from a verified prefix. See [the underlying classification](Frontier/Classification.lean) and [the general argument](../primitive-highways/Note.md).

## A residue that changes the answer

For `LLLLLLLLLLLLRLRR`, the prepared trajectory translates by (−2, 2) every 872 moves. Its occupied line *x + y = 268* contains 17 departures. A translation by the drift preserves the parity of *x*. The [drift key](../../TurmiteInterop/VisitCount.lean) subtracts whole copies of the drift to put *x* in {0, 1}. The representatives (0, 268) and (1, 267) both lie on this line. They account for 12 and 5 departures respectively. Five is the minimum over the occupied classes. Grouping by the determinant alone would give minimum 17.

Offset one agrees with phase zero on the first five turns. No nonzero offset agrees for 17 turns. The [Lean calculation](Frontier876/Audit.lean) thus explains how dropping the residue can hide flexibility. The same spelling supplies a [finite example from blank](INTERVALS.md#two-copies-in-one-interval) where two translated copies have different reads at every departure.

| Diagnostic on the same departures | New 45 | Last three batches |
| --- | ---: | ---: |
| Spellings compared | 45 | 177 |
| Minimum increased by grouping only by line | 23 | 106 |
| Genuine alternative missed with that minimum | 9 | 23 |

[Both groupings](Frontier876/Residue.lean) use the same checked departures. The coarser grouping is a diagnostic experiment. The Atlas data are unchanged. In the exact test, 41 rules have minimum one and one each have minima two, three, four and five.

## Scope and evidence

[Selection](generate_876.py) takes every frontier spelling with positional lag in (726, 876], independently of the predicted classification. The observed lags run from 732 to 876. Three words have length 12 and 42 have length 16. Lean checks primitivity, literal distinctness, visits, alternatives and totals on the supplied lists. The cumulative 735 periods contain 250,364 departures. The [external verifier](verify_876.py) checks completeness against the pinned inventory and compares all nine fields of each new survey record.

| New records | Count |
| --- | ---: |
| Period departures | 35,830 |
| Numerical moves from blank to proposed entrances | 67,661,655,722 |
| Blank moves proved in Lean | 368,640 |
| Moves still required by the scheduled proofs | 67,661,287,082 |
| Forward rays | 8,732 |
| Ordered phase comparisons | 192,268 |
| Distinct sites summed separately per spelling | 82,788 |

The [numerical walker](replay_frontier.cpp) went from blank to the proposed clock for each word. The [checker](verify_frontier.py) compared the bounds, pose and required phases of the saved tapes against the Lean export. All [45 receipts](frontier876-replay.csv) matched. Changing a required phase caused rejection on each word. These results are numerical evidence for the entrance premises.

The [cumulative schedule](Frontier876/Schedule.lean) now covers 1,137,199 moves on 715 spellings. It replaces the earlier 65,536-move control with its 131,072-move extension. The [partition](Frontier876/Coverage.lean) separates the original 20 panel-only rows. The [ledger](PROGRESS.md) distinguishes proof status across the 4,880 survey spellings.

## Reproduction

Use the pinned Lean toolchain, Python 3.10 or later and a C++17 compiler for numerical replay. From the repository root run

```sh
python3 -B studies/atlas-cohort/verify_double.py
python3 -B studies/atlas-cohort/verify_876.py --fresh --replay
python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer
```

Use a new CSV path and viewer directory. In the offline HTML, select a rule and then a translated block to compare all 17 poses and 16 pairs of reads. For a path with both turns, select `LRRRRLRRLRRLRLLR` and the block starting at 4,736. The two companion CSVs give the 45 records with source links and the 1,568 translations.

The verifier regenerates proposals, checks hashes, audits axioms, compiles the [library example](../../docs/IntervalReplay.md) and checks the exports against an independent reconstruction. `--fresh` requests cumulative kernel replay. `--replay` simulates the two shortest new entrances. Use `--all-replays` for all 45, or `--tapes DIRECTORY` for saved `RULE.tape` outputs. With no numerical flag it validates the stored summaries. See the [review record](REVIEW876.md) for checks actually run.

## Provenance

The [file manifest](frontier876-sources.csv) identifies the 45 MIT-licensed [Atlas certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases) by Liam Welsh. The adaptation changes the propagation import and placement of two axiom diagnostics. These trajectories and their propagation certificates were already known. The survey already predicted these outcomes. Grouping by the full drift follows Atharva Jillhewar’s displacement classes and Tim McNamara’s multicolour analysis. This study contributes Lean proofs of the predicted classifications on prepared panels, a diagnostic comparison with line-only grouping, verified prefixes and the interval replay method. See [the note](../primitive-highways/Note.md), [survey credits and data terms](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
