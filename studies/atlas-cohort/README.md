# Atlas classifications and onset times in Lean

[**When one wait suffices and two still matter**](RESULTS-COVERS.md) · [All 1,662 losses](LOSS1662.md) · [Blank pilot](LOSS-PILOT.md) · [Eight walks](SHORT4000.md) · [Six cells south, five west](NEXT-LENGTH.md) · [75,497,472 moves](PILOT-SEVENTY-TWO.md)

[**When the last shared witness disappears**](RESULTS-LOSS.md) · [Two ways to lose it](LOSS260.md) · [Two necessary waits](COVERS.md) · [Minimum readings](BY-LENGTH.md) · [427 blank paths](Sample427.lean) · [67,108,864-move control](PILOT-SIXTY-FOUR.md)

[**What can two snapshots prove?**](RESULTS-WAITS.md) · [Two-cell example](RESIDUE-COST.md) · [Initial waits on 45 walks](WAITS.md) · [418 blank paths](Sample418.lean) · [58,720,256-move control](PILOT-FIFTY-SIX.md)

[**How many highway tests can one cell defeat?**](RESULTS-FIVE-TEN.md) One cell explains five simultaneous interruptions on one walk and ten on another. The proofs distinguish an interruption from a wait for the first success.

[**Ten interruptions and the initial waits**](RESULTS-TEN.md) · [Proof from blank](Ten.lean) · [Counting from snapshots](../../docs/VisitResidues.md) · [403 paths](SAMPLE403.md) · [Independent control](PILOT-FORTY-EIGHT.md)

[**Five interruptions, one cell**](RESULTS-FIVE.md) · [All-lag proof](Five.lean) · [Reusable lemma](../../docs/Interruptions.md) · [385 paths](SHORT2000.md) · [LLRRLLR from blank](GAIN-FINISH.md) · [Period-172 prefix](PILOT-FORTY.md)

[**One highway switches corners**](RESULTS-SWITCH56.md) · [Blank proof](SwitchJoin.lean) · [Two-row theorem](../../docs/CornerRow.md) · [368 paths](SHORT1600.md) · [Visit bounds](GAIN-SEVENTY-TWO.md) · [Frame costs](PILOT-THIRTY-TWO.md)

[**Ten changes between losses**](RESULTS-SWITCH48.md) · [Interval theorem](../../docs/CornerInterval.md) · [Proof through 52,337,059](SWITCH48.md) · [348 paths](SHORT1300.md) · [133 necessary departures](GAIN-SIXTY-FOUR.md) · [Seven crossings](PILOT-TWENTY-FOUR.md) · [Review](REVIEW-SWITCH48.md)

[**One loss or two?**](RESULTS-SWITCH40.md) · [Ray test](../../docs/CornerRay.md) · [Identical windows](RESULTS-SWITCH40.md#what-a-local-observer-misses) · [31 landings](SWITCH40.md) · [331 paths](SHORT-MILLION.md) · [86 records](GAIN-FIFTY-SIX.md) · [Two exits](PILOT-SIXTEEN.md)

[**One landing, two losses**](RESULTS-SWITCH32.md) · [Gap parity and consecutive losses](../../docs/DoubleLoss.md) · [32 sites](SWITCH32.md) · [311 paths](SHORT700.md) · [55 records](GAIN-FORTY-EIGHT.md) · [Five exits](PILOT-EIGHT.md) · [Review](REVIEW-SWITCH32.md)

[**Fifty cells away and two losses at once**](RESULTS-SWITCH24.md) · [One-step geometry](../../docs/CornerLoss.md) · [27 first losses](SWITCH24.md) · [289 paths](SHORT508.md) · [Two exits](GAIN-FORTY.md) · [Bridge trials](BRIDGE-TRIAL.md) · [Scope](REVIEW-SWITCH24.md)

[**Twice around a square**](RESULTS-SWITCH16.md) · [Exact counts](../../docs/ExtremeVisits.md) · [Seven turns](../../docs/TurnPrefix.md) · [16,777,216 moves](SWITCH16.md) · [A 50-start window](GAP328.md) · [264 paths](Sample264.lean) · [One tile](GAIN-THIRTY-TWO.md) · [Bridge costs](BRIDGE-COST.md) · [Audit](REVIEW-SWITCH16.md)

[**Two permanent marks and one that disappears**](RESULTS-102375435.md) · [Control from blank](MEGA100.md) · [Switch](SWITCH-GUARD.md) · [Two interruptions](LINES.md) · [237 paths](SHORT19.md) · [37 readings](GAIN-TWENTY-FOUR.md) · [Evidence](REVIEW102375435.md)

[**Opposite corners**](RESULTS-92274688.md) · [Why sites return](OPPOSITE.md) · [Reusable site theorem](LastFailure/Intervals.lean) · [218 paths](SHORT18.md) · [One-cell test](GAIN-SIXTEEN.md) · [Proof and credit](REVIEW92274688.md)

[**Three gaps, one recovery phase**](RESULTS-83886080.md) · [Exact columns](GAP726.md) · [Reusable copy lemma](GapTypes/Blocker.lean) · [What readings hide](SHORT16.md) · [Remote marks](RETURN92.md) · [Evidence and credit](REVIEW83886080.md)

[**Two interruptions, one last mark**](RESULTS-75497472.md) · [Marked corners](MARKED196.md) · [General edge laws](GapTypes/Slide.lean) · [Same future readings](SHORT30.md) · [Conditional return after 92](RETURN92.md) · [Checks and credit](REVIEW75497472.md)

[**Nine interruptions on a primitive highway from blank**](RESULTS-67108864.md) · [Marked corners](RETURN60.md) · [Lean theorem](GapReturn60/Corners.lean) · [25 and a rigid case](SHORT25.md) · [154 paths](Sample154.lean) · [Gain alone](GAIN-ONLY.md) · [Verification](REVIEW67108864.md)

[**A highway rectangle can fail again**](RESULTS-58720256.md) · [First 14](Short26/Pilot.lean) · [26 and a rigid case](SHORT26.md) · [Two joint wraps](WRAP-CASES.md) · [128-case theorem](Sample128.lean) · [Exact gap schedule](GAP-BLANK.md) · [Checks and credit](REVIEW58720256.md)

Start with `python3 -B verify_switch16.py` for the new corner study. Run `python3 -B verify_sample264.py --output /new/path/paths264.html` for the full sample or `python3 -B extreme_visits.py --output /new/path/extreme-visits.html` for just the two passages. The latter command reads the checked literals without rebuilding the proofs.

Use `python3 -B verify_split168.py --fresh` for the two interruptions or `python3 -B verify_short19.py --pilot` for the first ten short paths. The [snapshot theorem](../../docs/Corner.md) and [guarded replay](../../docs/GuardedReplay.md) are available as library imports. For the viewer run `python3 -B corner_history.py --html /new/path/corners.html`. See the [verification guide](../../docs/Verification.md) for the full set of linked examples.

[**When do two edges move together?**](RESULTS-50331648.md) · [Short study](SHORT38.md) · [First 22](Short38/Pilot.lean) · [Combined 100](Short38.lean) · [Powers of LR](LR-POWERS.md) · [Late gap returns](GAP-RETURN.md) · [50,331,648 moves](MEGA48.md)

Run `python3 -B verify_short38.py --pilot` for the first 22. [Reproduction and scope](REVIEW50331648.md) covers all 38 new blank proofs, the interactive 100-case explorer and a wider numerical test.

[**Four clocks for a highway**](RESULTS-35252.md) · A short account of the 62 blank proofs, the completed prepared frontier and how to verify the pilot.

[62 blank proofs](SHORT62.md) · [Explorer](short62.html) · [Pilot](Short62/Pilot.lean) · [Census](Short62.lean) · [Multiple gaps](GAP-TYPES.md) · [Complete frontier](FRONTIER35252.md) · [41,943,040 moves](MEGA40.md) · [Review](REVIEW35252.md) · [Progress](PROGRESS.md)

Start with `python3 -B verify_short62.py --pilot` for the first 13. Run `python3 -B verify_short62.py --fresh` for all 62. The [proof export](short62-verified.csv) records four clocks for each literal rule. In 31 cases all four differ.

[Last failure and multiple gaps](LAST-FAILURE.md) · [Explorer](last-failure.html) · [Lean solver](LastFailure/Automatic.lean) · [Frontier through 24,504](FRONTIER24504.md) · [Review](REVIEW24504.md)

On blank `LLRL`, the first successful start is **256,284** and permanent success starts at **256,854**. [Two gaps](LastFailure/Classification.lean) persist even allowing arbitrary positive lags. One untouched mark gives [arbitrarily many gaps on seeded LLR](LastFailure/Many.lean) at lag 18.

[One more R](FINAL-R.md) · [Lean statements](FinalR.lean) · [Interactive comparison](final-r.html) · [Through lag 12,396](FRONTIER12396.md) · [Four priorities](PROGRESS.md) · [Review](REVIEW12396.md)

Two primitive rules differing by one final R have rectangle delays of **21 and zero** from blank. For [LLR](FinalR/LLR.lean), a rectangle succeeds at 39, fails at 52 and succeeds permanently from 56. See [lag reduction](Corner/Reduction.lean) for the obstruction and [permanent success](Corner/Permanent.lean) for a uniform upper bound on every translating observation tail.

[One right turn](SINGLE-RIGHT.md) · [Lean statements](SingleRight.lean) · [Compare the two tapes](single-right.html) · [Through lag 6,668](FRONTIER6668.md) · [Four priorities](PROGRESS.md) · [Review](REVIEW6668.md)

For the primitive family **LᵏR**, k ≥ 3, the blank path begins translating at 24k + 6, full readings follow at 24k + 7 and a full rectangle works at 24k + 8. [Lean](SingleRight.lean) proves the classification for every lag, for both orientations, and establishes the [visit histogram](SingleRight/Visits.lean) and [flexibility](SingleRight/Flexibility.lean) of LᵏR.

The [ledger](PROGRESS.md) counts **3,635 classifications from blank** among the [4,880 spellings in the fixed survey](../primitive-highways/survey/). These comprise the 3,171-path census, one of the [886 prepared paths](Frontier35252.lean) and 463 of the 823 separate cases (455 flexible and eight rigid). The remaining 885 prepared paths have matching numerical entrances and conditional proofs. The other 360 separate cases have survey predictions only.

The [schedule through lag 35,252](ScheduleSeventyTwo.lean) covers 866 spellings and 206,571,834 moves. The [long control](MEGA100.md) reaches its 102,375,435-move entrance from blank. The [previous spacing benchmark](EXIT-SPACING.md) and [adaptive comparison](benchmark_mega48.py) test checkpoint choices.

[Four onsets for LLLLLLRRRRLRL](THIRTEEN.md) · [All lags and rectangle bounds](THIRTEEN-ALL.md) · [Through lag 3,884](FRONTIER3884.md) · [Four priorities](PROGRESS.md) · [Review](REVIEW3884.md)

For the primitive rule `LLLLLLRRRRLRL`, the least period is 180 and the drift is **(2, 2)**. From blank the [first three thresholds](Thirteen/Onsets.lean) are **210** for position, **211** for pose and relative turns, and **233** for full observation. The first full rectangle works at **291** on [2, 6] × [−1, 6]. [Why the 58-move delay?](THIRTEEN.md#what-the-walk-can-distinguish) The proof also gives [exact board exits](THIRTEEN.md#earlier-board-exit) for the mirror, including the exit in Tim McNamara’s census.

[Shared rectangle at 259](PAIR259.md) · [Corner obstruction](CORNER.md) · [All lags and later starts](PAIR-ALL.md) · [Through lag 3,048](FRONTIER3048.md) · [Four priorities](PROGRESS.md) · [Review](REVIEW3048.md)

Two primitive rules with periods 78 and 82 first satisfy Tim McNamara’s full rectangle criterion at **259** on the same 4 × 7 box. [`Pair.pair_times`](PairAll.lean) proves the exact onsets from blank even when the rules can choose their lags and drifts independently. [`Pair.exact_interval`](PAIR-ALL.md) determines the minimum for every closed interval of later starts. [`Pair.synchronized`](PairAll.lean#L221) proves that at move 259 + 3,198*n* the smallest shared rectangle has dimensions (4 + 2*n*) × (7 + 2*n*).

The [schedule through lag 3,048](Frontier3048/Schedule.lean) covers 838 spellings. For the 14 new spellings at lags 2,144 to 3,048, each prefix reaches move 262,144. One proof reuses an earlier 256-move opening. The [earlier control](MEGA4.md) reaches 4,194,304. The [incremental benchmark](INCREMENTAL.md) tests selective imports and rebuilds after a change to a local or shared tile.

[Four onset times for LLLLLRRLLRLL](TWELVE.md) · [Any positive lag](TWELVE-ALL.md) · [Four priorities](PROGRESS.md) · [Review](REVIEW2060.md)

At the [previous cutoff of 2,060](FRONTIER2060.md), Lean classified 844 prepared frontier panels. The [earlier schedule](Frontier2060/Schedule.lean) covers 824 spellings, including 19 prefixes of 131,072 moves and a [control of 2,097,152](MEGA2.md). The [benchmark](MODULES.md) measures the cost of sharing tile values across proof modules.

[Earlier 24](FRONTIER1662.md) · [Three onset times](ELEVEN.md) · [Cross-rule benchmarks](CROSS.md) · [Earlier 31](FRONTIER1296.md) · [Checkpoint comparison](SPACING.md) · [524,288 moves](OCTA.md)

[Earlier 35](FRONTIER1124.md) · [Frequency checks](FREQUENT.md) · [262,144 moves](QUAD.md)

[Earlier 45](FRONTIER876.md) · [Interval replay](INTERVALS.md) · [Library guide](../../docs/IntervalReplay.md) · [Earlier 55](FRONTIER726.md) · [Earlier 77](FRONTIER576.md)

[Through lag 420](FRONTIER420.md), Lean checks 558 conditional panel results and 538 partial blank walks. [Patch replay](PATCH.md) extends all 106 new prefixes to 1,024 moves and one earlier proof to 16,384. [See the reusable API](../../docs/PatchReplay.md).

[Through lag 320](FRONTIER320.md), Lean checks 452 distinct frontier records under individual entrance hypotheses. The [moving verifier](MOVING.md) extends all 135 new prefixes through move 512 and one earlier walk through move 4,096.

[The frontier study through lag 256](FRONTIER256.md) adds 171 conditional classifications and [a tiled replay comparison](SPARSE.md). The earlier [segmented replay](SHORT.md) adds two further unconditional blank results and 126 conditional results. The [tracker](PROGRESS.md) accounts for all four priorities.

See also [the 19 rigid frontier cases and a flexible control](FRONTIER.md). Those 20 blank-start classifications have explicit entrance hypotheses and are separate from this census.

[Reusable theorem](../../docs/VisitCount.md) · [Census proofs](Cohort/Totals.lean) · [Rigid control](Cohort/Control.lean) · [Four priorities](PROGRESS.md) · [Original survey](../primitive-highways/survey/)

All **3,171 distinct literal spellings** in this cohort have flexible blank paths. Lean proves the least positive positional lag, signed displacement and minimum total number of visits at late sites for each row. On that same path, including the transient, compatible initial tapes can realise every positive multiple of the positional lag as the least observation period. Another compatible tape has no observational highway. Larger least lags and loss of periodicity require infinite initial paint.

| Source of positional evidence | Spellings | Primitive | Proper powers | Flexible | Rigid |
| --- | ---: | ---: | ---: | ---: | ---: |
| 86 certified openings with all suffixes through total length 16 | 3,158 | 3,135 | 23 | 3,158 | 0 |
| Shorter spellings using a certified power | 13 | 13 | 0 | 13 | 0 |
| **Cohort** | **3,171** | **3,148** | **23** | **3,171** | **0** |
| Separate control, excluded from the cohort | 1 | 1 | 0 | 0 | 1 |

The cohort cites **99 trace keys**. Its primitive spellings cite 98. A key names an Atlas source spelling. Distinct keys can share a path. Selection by certificate availability favours large suffix families, so these figures do not estimate prevalence. The [original note](../primitive-highways/Note.md) defines the two highway predicates and distinguishes prior contributions.

## Which claims does Lean prove?

The formal list is `AtlasCohort.cohort`. No theorem assumes the contents of a CSV, a simulator’s output or a measured entrance to the blank orbit. Python proposes a small witness for each opening. Lean checks each against its blank trajectory. A wrong witness cannot justify a row.

| Claim | Lean declaration or file |
| --- | --- |
| A site on a cleared tail is visited exactly as many times as its group occurs in one period | [`Plan.visit_count` and `Plan.minimum_of_check`](../../TurmiteInterop/VisitCount.lean) |
| Exact history block, prefix transport and power projection | [`historyBlock`, `Family.counts`, `Family.transport`, `powerPositions`](Cohort/Adapter.lean) |
| Family list equals the historical list of 86 entries | [`roster`](Cohort/Families.lean), [historical entries](Cohort/History/Atlas.lean) |
| Literal positive powers and residual suffixes for the 13 projections | [`projections`](Cohort/Projections.lean) and `Projection.geometry` |
| All suffixes, exact primitivity criterion and each row’s geometry | [`mem_suffixes`, `geometry`](Cohort/Rows.lean), [`primitive_iff`](Cohort/Primitive.lean) |
| Least lag, drift, first compatible nonzero phase and correspondence between the rotation test and flexibility | [`Row.positional`, `Row.first_spec`, `Row.flex_iff`](Cohort/Semantics.lean) |
| Every spelling occurs once, every row is flexible, and all spelling totals | [`unique_words`, `classified`, `census`](Cohort/Totals.lean) |
| Trace membership, uniqueness and both totals | [`traceKeys_spec`, `trace_totals`](Cohort/Traces.lean) |
| Primitive rigid control and its separation from the census | [`Control.rigid`](Cohort/Control.lean), [`control_check`](Cohort.lean) |

The aggregate proof checks distinct literal spellings using a bit set. `primitive_iff` proves that its executable predicate excludes exactly decompositions into two or more copies of a shorter word. The classification always uses the literal alphabet, including when a longer rule supplied the positional proof.

## Two paths with minimum two

**LLLRLLLR** has least positional lag 52 and drift (−2,−2). The minimum is two. Starting phases 0 and 1 both give LL, so a late group admits a choice. This case tests grouping by the full displacement. Replacing it with (−1,−1) would change the equivalence relation.

**LLRLRRLRLRRRLR** has least lag 196 and the same drift. Only phase 0 gives LL. Every compatible colouring therefore repeats its reads and headings at lag 196 from a common sufficient cut. The packed proof starts at blank, verifies a sufficient positional cut of 2,419 for the triple word and checks minimality. Projecting back to 14 phases preserves positions and visit counts. The rotation test then uses the 14-letter word. No assertion about the earliest onset is needed.

## Reproduction and trust boundary

From the repository root with Lean 4.37.1, Lake and Python 3.10 or later, run

```sh
python3 -B studies/atlas-cohort/verify.py --fresh
```

Add `--export /new/path/cohort.csv` to keep a CSV of the 3,171 rows. The output path must be new. [Export.lean](Export.lean) also supports `lake env lean --run Export.lean --control` from this directory. To use the formal results in this study, import `Cohort`. The reusable counting theorem is available with `import TurmiteInterop.VisitCount` and has no dependency on this census.

The [verifier](verify.py) checks 37 upstream sources, three additional historical sources and both generated files, then builds the study. It audits 114 named declarations including all 86 families against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The fresh option replays the complete import closure using Lean’s kernel. Finite proof checks use kernel reduction.

The external comparison independently expands the suffixes, finds matching positive powers and checks all nine fields of the [published survey](../primitive-highways/survey/results.csv) for every selected spelling and the control. It checks the pinned CSV digest. The correspondence to external file bytes is an I/O check. The Lean census is a theorem about the explicit list. Other illustrated entries and the exact onset columns of the Atlas are outside these totals.

## Provenance

Liam Welsh’s [TurmiteLean revision 2dc0a68](https://github.com/lcww1/turmite-lean/tree/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways) supplies the three files under [History](Cohort/History/). The LLLRLLLR source is unchanged. Two imports in Atlas use local module names. The packed checker uses six bits per counter to accommodate the control. The appended history accessor exposes the exact departure list together with its soundness proof. The verifier reverses these changes to check the original hashes. The [diagonal study](../diagonal-highways/proofs/SOURCES.md) supplies the common checker, short powers, literal walker and interop adapter.

The survey comes from Liam Welsh’s [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6), © 2026 Liam Welsh. See the [dataset attribution and CC BY 4.0 terms](../primitive-highways/survey/README.md#attribution). The grouping follows Atharva Jillhewar’s chronological criterion and Tim McNamara’s multicolour rank argument. The [source record](../../NOTICE.md) links their accounts and Hao Ke’s classical tests. OpenAI Codex developed this extension under Welsh’s direction.
