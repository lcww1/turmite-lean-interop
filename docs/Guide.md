# Using the bridge

This guide describes the combined research checkout. For the slim **v0.2.0** dependency, use the [release guide](https://github.com/lcww1/turmite-lean-interop/blob/b30188f94a4c303542e478921e7437d48e3c6e85/docs/Guide.md) and [worked examples](https://github.com/lcww1/turmite-lean-interop/blob/b30188f94a4c303542e478921e7437d48e3c6e85/docs/Reuse.md). In that release replay utilities need explicit imports and some research modules are absent.

## Pick the smallest useful import

| Import | Useful declarations |
| --- | --- |
| [`TurmiteInterop.Model`](../TurmiteInterop/Model.lean) | `Word`, `State`, `walk`, `Steady.Config`, `Steady.run`, `machine`, `encode`, `decode` and the period predicates |
| [`TurmiteInterop.PrefixRecovery`](../TurmiteInterop/PrefixRecovery.lean) | [Recovering an observation prefix](LastDeparture.md#recovering-a-missing-observation-prefix) with `SingleSite.prefix_recovery` and `SingleSite.prefix_recovery_in` |
| [`Tests.BusyAntMinima`](../Tests/BusyAntMinima.lean) | [Standard binary highway](BusyAntMinima.md) study with `Tests.BusyAnt.minimum_zero`, `minimum_one`, `optimal_zero` and `optimal_one` |
| [`TurmiteInterop.Geometry`](../TurmiteInterop/Geometry.lean) | `valid_blank`, `paint_blank`, `valid_walk`, `painted_walk`, `return_lag`, `avoids` |
| [`TurmiteInterop.Periods`](../TurmiteInterop/Periods.lean) | `same_period`, `period_iff` within the word model |
| [`TurmiteInterop.Bridge`](../TurmiteInterop/Bridge.lean) | `one_step`, `run_eq`, `run_decode`, `fixed_period_iff`, `period_sets`, `least_period_iff`, `highway_iff`, `highway_decode_iff` |
| [`TurmiteInterop.Seeds`](../TurmiteInterop/Seeds.lean) | The bridge plus `seed`, `valid_seed`, `painted_seed` |
| [`TurmiteInterop.Speed`](../TurmiteInterop/Speed.lean) | The bridge plus `Steady.steady`, `Steady.velocity`, `sublinear_of_no_highway` |
| [`TurmiteInterop.Classification`](../TurmiteInterop/Classification.lean) | [Fixed-path API](Classification.md) including `Itinerary.classify`, `Plan.spectrum`, `Plan.dichotomy` and `Plan.single_edit` |
| [`TurmiteInterop.RotationTest`](../TurmiteInterop/RotationTest.lean) | The classification plus `rotationTest` and `Plan.rotation_iff` |
| [`TurmiteInterop.VisitCount`](../TurmiteInterop/VisitCount.lean) | [Whole-path counts from a block](VisitCount.md) with `Plan.visit_count`, `Plan.minimum_of_check` and `checkAt_sound` |
| [`TurmiteInterop.CornerHistory`](../TurmiteInterop/CornerHistory.lean) | [Recover the path’s extremes from a snapshot](Corner.md) using `extreme_iff` for mixed words from blank |
| [`TurmiteInterop.ExtremeVisits`](../TurmiteInterop/ExtremeVisits.lean) | [Exact departure counts at every extreme](ExtremeVisits.md) with `FirstChange.exact` and [sharpness](../TurmiteInterop/FirstSquare.lean) at four times the initial run length |
| [`TurmiteInterop.CornerLifetime`](../TurmiteInterop/CornerLifetime.lean) | `Extreme.between` and `FirstChange.lost` describe permanent loss in a fixed direction |
| [`TurmiteInterop.CornerOrders`](../TurmiteInterop/CornerOrders.lean) | [Two losses across all four corners](CornerLoss.md#all-four-orders-together) with `Extreme.replacement`, `Extreme.all_losses`, `Extreme.unique_order` and `two_losses`. |
| [`TurmiteInterop.CornerRay`](../TurmiteInterop/CornerRay.lean) and [`VisibleRay`](../TurmiteInterop/VisibleRay.lean) | [One loss or two](CornerRay.md) on a unit square, with a snapshot test for mixed words |
| [`TurmiteInterop.DoubleLoss`](../TurmiteInterop/DoubleLoss.lean) | [Joint losses](DoubleLoss.md), their exact update, the count from gap parity and the sharp two-step bound via `Joint.count`, `DoubleStep.counts` and `no_three`. |
| [`TurmiteInterop.CornerLoss`](../TurmiteInterop/CornerLoss.lean) | [When a step displaces a corner](CornerLoss.md) using `Extreme.away_iff`, `Extreme.parity` and `FirstChange.return_iff`. |
| [`TurmiteInterop.CornerCertificate`](../TurmiteInterop/CornerCertificate.lean) | `Marks.history` certifies a complete list of extreme sites and counts. See the [22-site example](../studies/atlas-cohort/SWITCH16.md). |
| [`TurmiteInterop.TurnPrefix`](../TurmiteInterop/TurnPrefix.lean) | [Exact test for two blank-start paths](TurnPrefix.md) via `samePath_iff`, `SamePath.forces` and `TurnPrefix.suffices_for` |
| [`TurmiteInterop.LeastTranslation`](../TurmiteInterop/LeastTranslation.lean) | [Least positional lag from one block](LeastTranslation.md) with `checkLeast_sound` |
| [`TurmiteInterop.GroupedVisits`](../TurmiteInterop/GroupedVisits.lean) | [Sorted minimum check](LeastTranslation.md#using-the-same-block-for-visit-counts) with `Grouped.sound` |
| [`TurmiteInterop.SegmentedReplay`](../TurmiteInterop/SegmentedReplay.lean) | [Exact replay and checkpoints](SegmentedReplay.md) with `Frame.certify`, `Frame.Segment.append` and `Frame.chain_sound` |
| [`TurmiteInterop.SparseReplay`](../TurmiteInterop/SparseReplay.lean) | [Tiled checkpoints](SparseReplay.md) with `certify`, `Segment.append` and `chain_sound` |
| [`TurmiteInterop.ReplayTile`](../TurmiteInterop/ReplayTile.lean) | [Reuse a dense 16 × 16 prefix](SparseReplay.md) with `of_tile` and `decode_liftTile` |
| [`TurmiteInterop.MovingReplay`](../TurmiteInterop/MovingReplay.lean) | [One active tile](MovingReplay.md), `MovingReplay.run_eq` and `MovingReplay.certify` on existing sparse checkpoints. See the [checkpoint spacing measurements](../studies/atlas-cohort/SPACING.md) and [cross-rule comparison](../studies/atlas-cohort/CROSS.md) alongside the [module-sharing experiment](../studies/atlas-cohort/MODULES.md) and [2,097,152-move example](../studies/atlas-cohort/MEGA2.md) |
| [`TurmiteInterop.MovingProfile`](../TurmiteInterop/MovingProfile.lean) | `MovingReplay.loads_eq` relates logical tile loads to runs of departures in the mathematical walk |
| [`TurmiteInterop.PatchReplay`](../TurmiteInterop/PatchReplay.lean) | [Changed tiles only](PatchReplay.md), `PatchReplay.certify`, `chain_sound`, `ink_unlisted` and `unique` |
| [`TurmiteInterop.TileSupport`](../TurmiteInterop/TileSupport.lean) | `SparseReplay.Board.support` enumerates each nonzero key once and `length_support` verifies the count |
| [`TurmiteInterop.PatchDiff`](../TurmiteInterop/PatchDiff.lean) | `PatchReplay.diff` constructs the patch and `check_diff` proves equivalence on pruned snapshots |
| [`TurmiteInterop.CheckpointReplay`](../TurmiteInterop/CheckpointReplay.lean) | [Mixed checkpoints](CheckpointReplay.md), `chain_sound`, `resume` and `encode_eq` |
| [`TurmiteInterop.CheckpointCost`](../TurmiteInterop/CheckpointCost.lean) | Legal placements and a small exhaustive checker |
| [`TurmiteInterop.CheckpointAccounting`](../TurmiteInterop/CheckpointAccounting.lean) | `same_prices`, `realize` and `best_chain` relate prices to successful replays |
| [`TurmiteInterop.CheckpointPlanner`](../TurmiteInterop/CheckpointPlanner.lean) | `plan_best` certifies a single-pass planner for longer lists |
| [`TurmiteInterop.LocalReplay`](../TurmiteInterop/LocalReplay.lean) | [Translate a segment](LocalReplay.md) using a checked footprint and matching phases |
| [`TurmiteInterop.TurnReplay`](../TurmiteInterop/TurnReplay.lean) | Reuse the same turns with different initial phases and certify the target tape |
| [`TurmiteInterop.SeedTransfer`](../TurmiteInterop/SeedTransfer.lean) | Reuse another spelling's blank opening via the sum of the final phases |
| [`TurmiteInterop.IntervalReplay`](../TurmiteInterop/IntervalReplay.lean) | [Combine direct and translated steps](IntervalReplay.md) without supplying interior board snapshots. See the [frequent-source study](../studies/atlas-cohort/FREQUENT.md) for checks on actual walks. |
| [`TurmiteInterop`](../TurmiteInterop.lean) | All of the above |

Use `open TurmiteInterop` after the imports. Keep `Steady` qualified to distinguish the two meanings of `Highway` and the argument order of `shift`. Use `#check TurmiteInterop.fixed_period_iff` for the exact Lean type and `#print axioms TurmiteInterop.fixed_period_iff` to inspect dependencies.

## Match conventions before transferring a theorem

* The lattice is ℤ². Positive x points east and positive y points north. North, east, south and west have machine codes 0, 1, 2 and 3 respectively. `point` converts a pair to a function on `Fin 2`. `pair` reverses it.
* Time zero is the supplied state. At departure t, `old w s t` is the phase **before** the write. The ant turns according to that phase, increments the departure cell modulo the word length and advances one cell in its new heading. The incoming heading at t + 1 is the heading of that move.
* The first letter is the instruction for phase zero. From the north-facing blank start, RL first lands at (1, 0), while LR lands at (−1, 0). The [classic_run proof](../Tests.lean) identifies RL with `Steady.langton` at all times. Word rotations, reflections and phase shifts are never inferred.
* `Valid w s` bounds every phase, including cells the ant will never read. Encoding reduces modulo the alphabet size, so an invalid tape can lose information. `Painted s` says all phases outside a finite list are zero. It concerns initial colours, independently of visited history.
* `shift v z` adds v to z. On the machine side write `Steady.shift (point z) (point v)`. The lemma `point_shift` relates them.

## Choose a starting state

**Blank.** Use `blank`, `valid_blank w` and `paint_blank`. The heading is north and the position is the origin.

**A finite pattern.** Use `seed w cell direction marks`. Each mark pairs a cell with a `Fin w.turns.length`. Use `⟨1, by decide⟩` to specify phase 1 with a checked bound. The first entry for a repeated cell wins. All unlisted sites have phase zero. The lemmas `valid_seed` and `painted_seed` discharge both side conditions. See [Client.lean](../examples/Client.lean).

**An existing machine configuration.** If `c : Steady.Config 2 4 (n+1)` and `len : w.turns.length = n+1`, then `valid_decode len c` checks the decoded tape and `encode_decode c` recovers c exactly. Supply `h : Steady.FinitelyMany c 0` to `painted_decode h`. Given a proof of `Steady.Highway (machine w n) c`, apply `(highway_decode_iff len h).mpr` to obtain the word-side result. For an arbitrary background colour, prove a separate change-of-phase result first.

## Why the original lag survives

Suppose `Translates w s N p v` with p positive and v nonzero. Each site has finitely many visits on the tail. In fact, `return_lag` bounds the separation of any two such visits by `horizon p v`. Thus `avoids` lets the head eventually avoid every site in any fixed finite list.

Compare the tape at N with its shifted counterpart at N + p. Both have finite support, by `painted_walk`. At sufficiently late times t, the corresponding departure sites at t and t + p were both blank at those two cuts. Between the cuts and the departures, visits match one for one under translation. Each paired visit performs the same local increment. The two reads therefore agree. The incoming headings also agree once both preceding moves lie in the translating tail.

This proves `same_period` with an onset A ≥ N, without multiplying p. It does not identify the earliest possible A. The bridge uses the full-run equality to move this result to the finite control. Quantifying over vectors gives `period_sets`, an equality of predicates on natural numbers. This is why least periods transfer in both directions. An arbitrary witness of a period never by itself proves minimality.

### What happens without finite paint?

The [diagonal highway study](../studies/diagonal-highways/) gives an explicit counterexample in the library's own types, [`PowerTransfer.fails_without_finite_paint`](../studies/diagonal-highways/proofs/PowerTransfer.lean). It also shows that a single painted cell can delay the earliest observational onset by an arbitrarily large amount. Both results use `run_eq`, which holds for valid infinite tapes.

## Reusing existing work

For a geometric identity that only needs position translation, import [Short38.Edges](../studies/atlas-cohort/Short38/Edges.lean). The [proof guide](../studies/atlas-cohort/SHORT38.md#reuse) shows how to import one blank certificate or the combined census. Other independent entry points are [LRPowers](../studies/atlas-cohort/LRPowers.lean), [GapReturn](../studies/atlas-cohort/GapReturn.lean) and [Mega48Handoff](../studies/atlas-cohort/Mega48Handoff.lean).

For a [worked example with four exact onset clocks](../studies/atlas-cohort/SHORT62.md), a single word module and [the spectrum lemmas](../studies/atlas-cohort/Short62/Spectrum.lean) suffice. The [predecessor proof](../studies/atlas-cohort/Short62/Predecessor.lean) needs no certificate data. [ReplayCut.cut](../TurmiteInterop/ReplayCut.lean) extracts a shorter verified segment when the desired clock falls inside an interval.

To determine **all** successful and failed starts at a fixed translating lag, see [The last failed highway rectangle](../studies/atlas-cohort/LAST-FAILURE.md#reuse-in-lean). In the Atlas study, `import LastFailure` and open `AtlasFrontier.LastFailure`. A proof of `Translation.Events`, a positive period and nonzero drift give `solve_correct`. Use `Correct.query` on an offset from the specified tail start, or `Correct.last` and `Correct.none_iff` for the absolute last failure. Use [`Gaps.spec`](../studies/atlas-cohort/LastFailure/Gaps.lean) with `Correct.heights` for all gap starts and `Gaps.count` for their number. For a long prehistory, reuse checkpoint proofs with `checkpoints_correct` or certify a compressed profile with `sound`. The [examples](../studies/atlas-cohort/LastFailure/Examples.lean) use both signs of drift.

To compare the first and permanent rectangle times, see [One more R](../studies/atlas-cohort/FINAL-R.md). The study module [`Corner.Permanent`](../studies/atlas-cohort/Corner/Permanent.lean) gives `Rectangle.permanent_iff` for eventual existence and `Rectangle.divisor` for changing the lag on a known observation tail. [`FinalR`](../studies/atlas-cohort/FinalR.lean) provides examples and the [LLR exception](../studies/atlas-cohort/FinalR/LLR.lean). These imports use the optional Atlas study.

For one proof covering infinitely many blank starts, see [LᵏR](../studies/atlas-cohort/SINGLE-RIGHT.md). In the optional Atlas study, import [`SingleRight`](../studies/atlas-cohort/SingleRight.lean). The namespace `AtlasFrontier.SingleRight` contains `clocks` for all lags, `tight` for the first rectangle, `trace` for the literal old phases and `classified` for the Interop result. A parameter is an ordinary natural number in a theorem, so no code generation is needed to instantiate it.

For a new example, [`Corner.Region`](../studies/atlas-cohort/Corner/Region.lean) extends full rectangles to later starts and larger lags on a forward-invariant region with blank exterior. [`Corner.Reflection`](../studies/atlas-cohort/Corner/Reflection.lean) mirrors exact thresholds while exchanging L and R. [`Balance.Encode`](../studies/atlas-cohort/Balance/Encode.lean) characterises the possible frames for any sparse snapshot. It can be imported without a large control.

For an onset proof in `studies/atlas-cohort`, start with [the four thresholds](../studies/atlas-cohort/TWELVE.md). `Twelve.Comparison` checks a finite series of paired readings. `Twelve.Persistence` shows how an unvisited mismatch excludes rectangles. `Twelve.Delay` moves a certificate to later times when the panel has room. Import `Corner.Onset` for [`AtlasFrontier.onset_bound`](../studies/atlas-cohort/Corner/Onset.lean#L14), which rules out an earlier start for a second commuting, injective action. The [worked proof](../studies/atlas-cohort/TWELVE-ALL.md) treats all positive lags.

For drift (2, 2), see the [13-letter example](../studies/atlas-cohort/THIRTEEN.md). Import [`Corner.Gap`](../studies/atlas-cohort/Corner/Gap.lean) for the argument from paired readings and [`Thirteen.Onsets`](../studies/atlas-cohort/Thirteen/Onsets.lean) for the resulting lag classification. The speed alone allows a candidate lag of 90, half the observed period. Comparing the positions at 233 and 323 rules it out. [`Thirteen.Geometry`](../studies/atlas-cohort/THIRTEEN-ALL.md) treats full rectangles and [`Thirteen.Exit`](../studies/atlas-cohort/Thirteen/Exit.lean) gives exact first exits and counts of distinct sites for a family of square boards. Import [`Thirteen`](../studies/atlas-cohort/Thirteen.lean) for `four_onsets` and `smallest` in the namespace `AtlasFrontier.Verified.LLLLLLRRRRLRL`. The latter gives the smallest rectangle covering any closed interval of admissible starts.

To exclude an earlier rectangle, import [`Corner`](../studies/atlas-cohort/Corner.lean) in the study. Start with an exact observational onset and one later valid certificate. Find two departures forcing a column and a row. At their intersection, check that the phase at observational onset differs from the phase at its translated copy one period later. The later certificate must contain that translated site. For reference drift (1, 1), [`AtlasFrontier.Rectangle.corner_bound`](../studies/atlas-cohort/CORNER.md) gives a lower bound for every candidate lag and drift. For other reference drifts use `corner_bound_projected` with a positive integer projection of the drift, or `corner_bound_of_cover` with explicit bounds on the departure times. See the [two applications](../studies/atlas-cohort/Pair259/Minimality.lean) at move 259.

Import [`PairAll`](../studies/atlas-cohort/PairAll.lean) for `AtlasFrontier.Pair.pair_times` and `AtlasFrontier.Pair.synchronized`. The first gives [both onset lists](../studies/atlas-cohort/PAIR259.md). The second determines the [smallest common rectangle at simultaneous period boundaries](../studies/atlas-cohort/PAIR-ALL.md). For a fixed box covering any closed interval of later starts use `AtlasFrontier.Pair.exact_interval`. Import `Corner.Turns` for [the equivalence between repeating turns and translating poses](../studies/atlas-cohort/CORNER.md#a-related-theorem-for-turn-sequences).

Within `studies/atlas-cohort`, [`Eleven.Rectangle`](../studies/atlas-cohort/Eleven/Rectangle.lean) turns McNamara’s rectangle criterion into repeating events. [`Eleven.Mirror`](../studies/atlas-cohort/Eleven/Mirror.lean) transports the result to a reflected rule. [`Frontier1662.PhaseLimit`](../studies/atlas-cohort/Frontier1662/PhaseLimit.lean) checks the first disagreement of two starting phases. [`Frontier1296.Cross`](../studies/atlas-cohort/Frontier1296/Cross.lean) gives the exact change in logical tile loads when joining checkpoint intervals. These imports are study modules.

For large replay proofs, [`Mega8`](../studies/atlas-cohort/MEGA8.md) extends a proved endpoint from 4,194,304 to 8,388,608 moves across five changes of frame. Import [`Repack`](../studies/atlas-cohort/REPACK.md#reuse) to split either the equality of two decoded boards or a support count into row intervals. `Repack.joinEq` and `Repack.joinCount` require adjacent intervals. [`Mega8.support_count`](../studies/atlas-cohort/Mega8.lean) joins 16 such counts. If you share tile values across modules, the [incremental benchmark](../studies/atlas-cohort/INCREMENTAL.md) shows how to measure which imports and rebuilds an edit affects.

The normal package declares its own scoped types. A theorem about an original `TurmiteLean.Highways.State` cannot simply be applied to a separate `TurmiteInterop.State`. Use the [original-source build](Verification.md#original-source-build) when type identity matters. For a different upstream revision, first check the rule phase, heading convention, write time and definition of highway. Keep a new adapter separate and give it an explicit revision and a client theorem.
