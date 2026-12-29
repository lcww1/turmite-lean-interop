# Atlas classifications through positional lag 1,296

[Lean results](Frontier1296.lean) · [Checkpoint measurements](SPACING.md) · [Long control](OCTA.md) · [Review](REVIEW1296.md) · [Four priorities](PROGRESS.md) · [Earlier 35](FRONTIER1124.md)

**All 31 additions are primitive and flexible on their prepared panels.** This brings the prepared-panel census to 801 distinct frontier spellings, 782 flexible and 19 rigid. The corresponding claims about blank paths remain conditional on entrance. For each new rule Lean proves 32,768 moves from blank. The numerical simulations matched all 31 proposed entrances. The remaining walks to those entrances still need proofs.

## What is proved

Fix a rule, the initial pose and the entire position sequence of the prepared walk. Write *p* for its least positive translating lag. For every positive integer *d*, there is an initial tape that produces those positions with least observational lag *pd*. Another initial tape produces those positions with no observational highway. Observations include heading and the phase read. The witnesses may have infinite support. Each individual starting tape has a deterministic evolution.

The [classification theorem](Frontier1296.lean) proves the translation, least positional lag, minimum visit count and both clauses of [`Flexible`](Frontier/Classification.lean#L13-L17), including the witness without an observational highway. Its second conclusion applies to the entire blank path when [`Record.Hit`](Frontier/Record.lean) holds at the stated clock. See [the definitions](Frontier/Classification.lean) and [general argument](../primitive-highways/Note.md).

The [selector](generate_1296.py) takes every frontier word with 1,124 < *p* ≤ 1,296, without filtering on predicted outcome. This gives one word of length 12 and 30 of length 16, with lags from 1,128 to 1,296. The [Lean census](Frontier1296.lean) checks 36,066 period departures. The minimum is one in 28 cases, two in two cases and eight in one. The 801-word list comprises 322,104 period departures. Completeness against the external catalogue is checked computationally.

## Why eight visits matter

For `LLLLLLLLLRLLLLRR` the prepared path translates by (2, 2) every 1,296 moves. Translation preserves both *y − x* and the parity of *x*. A single line can therefore contain two classes. The [worked proof](Frontier1296/Residue.lean) exhibits the two lines that determine the different minima.

| Line | Even *x* | Odd *x* | Combined |
| --- | ---: | ---: | ---: |
| *y − x* = 57 | 8 | 8 | 16 |
| *y − x* = 79 | 9 | 0 | 9 |

For drift (2, 2), [`driftKey`](../../TurmiteInterop/VisitCount.lean#L22-L24) records the representative with *x* equal to 0 or 1. On the first line the keys are (0, 57) and (1, 58), and on the second they are (0, 79) and (1, 80).

The [exact minimum](Frontier1296/Batch01.lean) is eight, attained twice on the first line. Only occupied classes enter the minimum. Merging classes changes which line supplies the minimum. It becomes [nine on the second line](Frontier1296/Compare01.lean).

The word begins with nine left turns. Starting at phase one gives the same first eight turns as starting at phase zero. On the ninth departure, phase one has reached the first right turn. No other positive phase agrees for eight turns. Lean proves that for this word the rotation test passes **if and only if the required number of visits is at most eight**. Thus an error of one visit can hide flexibility.

## Counting all alternatives

The [offset lemmas](Frontier1296/Threshold.lean) apply to any word. They enumerate precisely the compatible nonzero starting phases, prove uniqueness of entries and show that increasing the required visit count can only remove options. Two consecutive tests with opposite results give the cutoff for every visit count.

The [comparison](Frontier1296/Residue.lean) counts **218 pairs of a spelling and a compatible positive phase** at the exact minima. Whole-line grouping leaves 140. These counts concern a least-visited late site for each spelling. They do not count initial tapes or distinct highways.

* For 19 spellings the two lists agree.
* Seven lose some options but keep a positive phase.
* Five lose all options. The lag-1,296 rule is the only one in this batch with exactly one alternative and the only one that fails with one additional visit.

These deductions combine several Lean results. In `alternatives` the two uniqueness counts are each one, and `Example.line_split` and `Example.cutoff` identify the witness. The 12 changed lists must each have a changed minimum, and `line_counts` finds exactly 12 inflated minima. By `line_subset` all 12 therefore lose options. Across the five batches since lag 420 the [combined diagnostic](Frontier1296/Residue.lean) finds 142 inflated minima and 41 failed tests among 243 spellings. Whole-line grouping is a deliberately simplified comparison. The survey predictions agree with the full drift calculation.

## Blank prefixes and entrance checks

The [openings](Frontier1296/Seeds.lean) use 18 direct proofs and 13 verified transfers. The [Python audit](verify_1296.py) identifies four donors from earlier batches and nine within this batch. Each [prefix](Frontier1296/Walk.lean) starts with a 256-move opening, takes another 768 moves to the first 1,024 boundary and then uses 31 full intervals. The wider frame is [−56, 72) × [−56, 56). The [generator](generate_direct.py) supplies 33 snapshots per word. This spacing was chosen to keep deposited proofs compact. The [timings](SPACING.md) come from a separate fixed segment of the long control.

| Scope | Proved moves | Remaining moves to proposed clocks |
| --- | ---: | ---: |
| New 31 | 1,015,808 | 56,168,218,016 |
| All 781 scheduled spellings, including these 31 | 3,140,143 | 1,488,678,375,278 |

The [schedule](Frontier1296/Schedule.lean) replaces the earlier control with a [524,288-move proof](OCTA.md). Its [partition](Frontier1296/Coverage.lean) leaves the first 20 frontier records unscheduled. The [compact continuation](Frontier1296/Verified.lean) also allows the remaining control obligation to start from the smaller repacked endpoint.

The full run used all 31 saved tapes (`--tapes`). To repeat the simulations from scratch use `--all-replays`. Across 56,169,233,824 simulated moves the numerical [receipts](frontier1296-replay.csv) matched all poses and 219,997 ordered phase comparisons on 9,640 rays, with 111,098 distinct sites summed across rules. Lean checks the [finite ray cutoffs](Frontier1296/Windows.lean). Using `resume_plan` still requires a bound on subsequent writes and a proof of the required final pose and phases.

## Reproduction

From the repository root with the pinned Lean toolchain, Python 3.10 or later and a C++17 compiler, run

```sh
cd studies/atlas-cohort
python3 -B verify_1296.py --replay
python3 -B verify_octa.py
python3 -B benchmark_spacing.py
python3 -B verify_spacing.py
python3 -B progress.py /tmp/atlas1296.csv --tracker /tmp/atlas1296-viewer
```

Choose new output paths. Open `Atlas-progress-1296.html` to compare every phase choice, inspect the timing and control results, or filter the survey. The annotated table is `Atlas-31-verified.csv`.

The [main verifier](verify_1296.py) checks the stored numerical summaries by default. With `--replay` it simulates the two shortest new entrances. Replace that flag with `--all-replays` for all 31, or use `--tapes DIRECTORY` for saved `RULE.tape` files. Add `--fresh` to replay the aggregate proof and all its imports. See [the review record](REVIEW1296.md) for the checks performed here.

Build `Frontier1296` for panels alone, `Frontier1296.Threshold` for the offset lemmas or `Octa` for the longer control. `Frontier1296.Verified` includes earlier batches. The root library remains independent of these studies.

## Provenance

The [manifest](frontier1296-sources.csv) pins Liam Welsh’s 31 MIT-licensed [Atlas propagation certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). The adaptation changes an import and the placement of two axiom diagnostics. The trajectories and their propagation certificates were already known, and the survey predicted the classifications. The full drift grouping follows Atharva Jillhewar’s displacement classes and Tim McNamara’s multicolour treatment. The present work verifies the classifications, phase sets and partial blank walks and compares checkpoint spacings. See [the note](../primitive-highways/Note.md), [survey attribution and data terms](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
