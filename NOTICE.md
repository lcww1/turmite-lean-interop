# Sources and attribution

TurmiteLean Interop is an MIT-licensed library by Liam Welsh (lcww1), developed with OpenAI Codex. See LICENSE.

The literal rule, pose, tape and geometric estimates are adapted from Liam Welsh's [TurmiteLean](https://github.com/lcww1/turmite-lean/tree/e4e33e570cc340b361f04c3693ec2bc095675ee0/studies), in particular the coverage word walker and the short-powers Memory files, under the same MIT terms. The standard build includes only the relevant definitions and lemmas.

The finite machine, direction and control definitions, coordinate identities and speed proof are adapted from Oliver Boersma's [Steady.lean](https://github.com/oliverboersma/langtons-ant-4x4/blob/5596abe20bf15174450d7d2b05ef32931a3fd680/lean/Steady.lean). Copyright (c) 2026 oliverboersma. Retain the [MIT notice](docs/Boersma-MIT.txt) with copies. This port splits the file, uses Lean modules, scopes the declarations under TurmiteInterop.Steady and omits unrelated examples. Boersma credits Claude for assistance. The speed theorem and record argument are due to [T. S. McNamara](https://github.com/timClicks/turmite-autoresearch/blob/de818dd1d193580089bdfe5ceeb354ad03c3d71e/experiments/active/2026-12-record-speed/PROOF.md).

This project contributes the fixed-period argument, conversions, comparison proofs, tests, documentation and packaging. Codex generated the new code, proof scripts and documentation under Welsh's direction. Attribution to prior work does not imply endorsement or independent review. No priority claim is made.

The optional original-source build checks 32 exact files against scripts/upstream.csv. It uses both original sets of declarations in place of the scoped models. Its proof statements and bodies come from the same library sources.

## Fixed-path classification and survey

For the classical ant, [Atharva Jillhewar](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) groups phases modulo the full drift and orders visits at each site. [Hao Ke](https://www.kehao.me/papers/langtons-ant-four-cell-port/paper-v0.2.1-reading-20261101.pdf#page=3) gives first-contact and finite parity tests. Tim McNamara’s turmite-autoresearch project [credits both sources](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L9-L16) and develops the [multicolour rank formula, finite exceptions and exact fixed-lag suffix](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). Its [primitive single-visit example](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L222-L231) and [turn-preserving edits](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/archive/2026-10-highway-preconditions/README.md#L221-L224) precede this study.

The Lean development transports the set of admissible starting phases by a time shift and classifies possible observation periods on a fixed path with unrestricted initial support. It reuses the earlier square-gap argument in PowerTransfer. The [study](studies/primitive-highways/) credits the TurmiteLean geometry, the [survey](studies/primitive-highways/survey/) records the Atlas version, data attribution and reuse terms, and the [note](studies/primitive-highways/Note.md#5-relation-to-prior-work) distinguishes the contributions. OpenAI Codex developed this extension under Liam Welsh's direction. See the [review record](studies/primitive-highways/REVIEW.md) for the scope of the automated critique by Claude Code.

## Visit counts and Atlas census

The [visit-count theorem](TurmiteInterop/VisitCount.lean) formalises the correspondence between visits and phases grouped by full displacement, following Jillhewar and McNamara as credited above. The [Atlas census](studies/atlas-cohort/) adapts three further files from Liam Welsh’s [prefix certificates](https://github.com/lcww1/turmite-lean/tree/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways). Its [provenance notes](studies/atlas-cohort/README.md#provenance) describe the six-bit counter change, history proof, source verification, authorship and survey attribution.

## Frontier certificates

The optional [frontier study](studies/atlas-cohort/FRONTIER.md) reuses Liam Welsh’s [propagation proof and case certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean), © 2026 Liam Welsh, under the [same MIT licence](LICENSE). The [source check](studies/atlas-cohort/verify_frontier.py) recovers the upstream hashes. The case inventory and survey use the [Atlas attribution and data terms](studies/primitive-highways/survey/README.md#attribution). The classification continues the work credited above on phase grouping and multicolour visits. OpenAI Codex developed the least-lag and grouped minimum checks, frontier adaptation, finite entrance reduction and independent replay under Welsh’s direction.

## Segmented replay and short frontier cases

The [segmented verifier](TurmiteInterop/SegmentedReplay.lean) adapts the digit replacement proof in Liam Welsh’s [TurmiteLean PackedReplay](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/PackedReplay.lean) and the rectangular indexing proof in his [Atlas propagation module](studies/atlas-cohort/Frontier/Atlas/Propagation.lean). The additional [126 source files](studies/atlas-cohort/short-sources.csv) use the same MIT terms as the earlier frontier cases. The [study](studies/atlas-cohort/SHORT.md#provenance) credits previous reports of both example highways and records the scope of the new verification. The classical demonstration uses the literal walker. It does not import a classical highway proof from another project. OpenAI Codex developed these additions under Liam Welsh’s direction.

## Frontier through lag 256 and sparse replay

The next [171 Atlas case files](studies/atlas-cohort/frontier256-sources.csv) follow the same MIT licence, adaptation and survey terms as the earlier frontier certificates. The [study](studies/atlas-cohort/FRONTIER256.md) continues the visit argument credited above. The [tiled checker](TurmiteInterop/SparseReplay.lean) and [prefix conversion](TurmiteInterop/ReplayTile.lean) reuse the dense digit lemmas and literal walker. OpenAI Codex developed these additions under Liam Welsh’s direction. The [review record](studies/atlas-cohort/REVIEW256.md) describes the scope of the Claude Code critique.

## Frontier through lag 320 and moving replay

The [135 additional case files](studies/atlas-cohort/frontier320-sources.csv) use the same MIT licence and upstream adaptation as the earlier frontier files. The [report](studies/atlas-cohort/FRONTIER320.md) credits prior research and links the Atlas data terms. The [moving checker](TurmiteInterop/MovingReplay.lean) and [tile counts](TurmiteInterop/MovingProfile.lean) reuse the sparse and dense verifiers. OpenAI Codex developed these additions under Liam Welsh’s direction. The [review record](studies/atlas-cohort/REVIEW320.md) describes the scope of the Claude Code critique.

## Frontier through lag 420 and relative checkpoints

The [106 further Atlas case files](studies/atlas-cohort/frontier420-sources.csv) follow the same MIT licence, adaptation and survey terms. The [classification study](studies/atlas-cohort/FRONTIER420.md) credits the earlier visit and multicolour analyses. The [patch library](docs/PatchReplay.md) extends the moving verifier. OpenAI Codex developed these additions under Liam Welsh’s direction. The [review](studies/atlas-cohort/REVIEW420.md) records the scope of the Claude Code critique.

## Frontier through lag 576 and checkpoint reuse

The [77 additional case files](studies/atlas-cohort/frontier576-sources.csv) reuse the same MIT-licensed Atlas proofs by Liam Welsh with the same import and diagnostic changes. The [report](studies/atlas-cohort/FRONTIER576.md) credits the original trajectories and the earlier work on displacement classes and multicolour highways. The progress ledger and derived CSV retain the [Atlas survey attribution and data terms](studies/primitive-highways/survey/README.md#attribution). The [checkpoint experiment](studies/atlas-cohort/REUSE.md) reuses the earlier verified prefix.

## Frontier through lag 726 and local computations

The [55 case files](studies/atlas-cohort/frontier726-sources.csv) follow the same MIT licence and adaptation of Liam Welsh’s Atlas certificates. The [study](studies/atlas-cohort/FRONTIER726.md) credits the earlier displacement and multicolour work. The [survey credits and data terms](studies/primitive-highways/survey/README.md#attribution) apply to the ledger and derived tables. OpenAI Codex developed the [replay extensions](docs/LocalReplay.md) and study under Liam Welsh’s direction. The [review record](studies/atlas-cohort/REVIEW726.md) describes Claude Code’s critique.

## Frontier through lag 876 and interval replay

The [45 case files](studies/atlas-cohort/frontier876-sources.csv) continue the MIT-licensed adaptation of Liam Welsh’s Atlas certificates. See [provenance](studies/atlas-cohort/FRONTIER876.md#provenance) for the earlier mathematical work. The [survey credits and data terms](studies/primitive-highways/survey/README.md#attribution) apply to the ledger and derived tables. OpenAI Codex developed [interval replay](docs/IntervalReplay.md) and the study under Liam Welsh’s direction. The [review record](studies/atlas-cohort/REVIEW876.md) describes Claude Code’s contribution.

## Frontier through lag 1,124 and frequent sources

The [35 case files](studies/atlas-cohort/frontier1124-sources.csv) adapt Liam Welsh’s MIT-licensed Atlas propagation certificates on the same terms. The [study](studies/atlas-cohort/FRONTIER1124.md#provenance) identifies prior displacement-class work and the existing survey predictions. The [prefix proofs](studies/atlas-cohort/Frontier1124/Schedule.lean), [frequency checks](studies/atlas-cohort/Frontier1124/Frequency.lean) and [long control](studies/atlas-cohort/QUAD.md) are developed here.

## Frontier through lag 1,296 and checkpoint comparison

The [31 additional cases](studies/atlas-cohort/frontier1296-sources.csv) use the same MIT-licensed Atlas sources by Liam Welsh. See [provenance](studies/atlas-cohort/FRONTIER1296.md#provenance) for the adaptations and prior mathematical work. This study adds [phase enumeration](studies/atlas-cohort/Frontier1296/Threshold.lean), [blank prefixes](studies/atlas-cohort/Frontier1296/Schedule.lean), a [longer control](studies/atlas-cohort/OCTA.md) and [checkpoint measurements](studies/atlas-cohort/SPACING.md).

## Frontier through lag 1,662 and a separate blank proof

The [24 additional cases](studies/atlas-cohort/frontier1662-sources.csv) adapt the same MIT-licensed Atlas sources by Liam Welsh. See [provenance](studies/atlas-cohort/FRONTIER1662.md#provenance). The [eleven-letter case](studies/atlas-cohort/ELEVEN.md#what-is-reused-from-mcnamara) credits the volunteer Langton’s Ant Project for the earlier report and Tim McNamara for the rectangle criterion and sampled witness for the mirror. The Lean rectangle and reflection proofs reconstruct the witness. The optional comparison runs McNamara’s original checker in a separate local checkout.

## Frontier through lag 2,060 and four onset times

The [19 added cases](studies/atlas-cohort/frontier2060-sources.csv) adapt Liam Welsh’s MIT-licensed Atlas sources. See [provenance](studies/atlas-cohort/FRONTIER2060.md#provenance). The [twelve-letter example](studies/atlas-cohort/TWELVE.md#prior-reports-and-mcnamaras-test) credits the volunteer Langton’s Ant Project for the earlier report, the Atlas for its recorded onsets and Tim McNamara for the rectangle criterion and sampled witness for the mirror. The Lean proofs reconstruct the blank walk and witness. The optional comparison runs the pinned upstream checker in a separate process.

## Frontier through lag 3,048 and the shared rectangle at 259

The [14 added cases](studies/atlas-cohort/frontier3048-sources.csv) adapt Liam Welsh’s MIT-licensed Atlas certificates on the same terms. See the [frontier study](studies/atlas-cohort/FRONTIER3048.md) and [survey credits and data terms](studies/primitive-highways/survey/README.md#attribution).

The [two blank walks](studies/atlas-cohort/PAIR259.md#flexibility-and-previous-reports) credit the volunteer Langton’s Ant Project for the earlier reports and the Atlas for the periods, drift and first three distinct onset times. Tim McNamara supplied the rectangle criterion and published successful tests for the reflected rules at moves 428 and 436. The [corner argument](studies/atlas-cohort/CORNER.md) and [shared rectangle proofs](studies/atlas-cohort/PAIR-ALL.md) establish the earliest start at 259 and the minimum dimensions throughout any finite interval of later starts. The optional comparison runs McNamara’s pinned checker separately.

## Frontier through lag 3,884 and the 13-letter example

The [11 additions](studies/atlas-cohort/frontier3884-sources.csv) adapt Liam Welsh’s MIT-licensed Atlas certificates on the same terms. See the [frontier study](studies/atlas-cohort/FRONTIER3884.md) and [survey credits and data terms](studies/primitive-highways/survey/README.md#attribution).

For [`LLLLLLRRRRLRL`](studies/atlas-cohort/THIRTEEN.md#attribution-and-checks), the Atlas records the first three onset times, period and drift, and credits the volunteer Langton’s Ant Project for an earlier traversal up to reflection and a cyclic change of starting step. Tim McNamara supplied the rectangle criterion and checker. His morphology scan records [the mirror rule’s finite-board exit](studies/atlas-cohort/THIRTEEN.md#earlier-board-exit). The Lean proofs establish [the first rectangle and unrestricted onset bounds](studies/atlas-cohort/THIRTEEN-ALL.md) and derive the exit as one member of a family. The optional comparison runs McNamara’s pinned checker separately with the mirror states, lags and drift supplied here.

## One right turn and the frontier through lag 6,668

The [LᵏR study](studies/atlas-cohort/SINGLE-RIGHT.md) uses the elementary cycle and phase words of Anahí Gajardo, Victor Lutfalla and Michaël Rao, [*Ants on the highway*, §4](https://arxiv.org/pdf/2409.10124#page=9), and Victor Lutfalla’s [discussion of odd exponents](https://arxiv.org/pdf/2506.10482#page=6). The [trace proof](studies/atlas-cohort/SingleRight/Trace.lean) identifies the two complementary blocks read from blank. The rectangle conditions are Tim McNamara’s. His [archived samples](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv) and the Atlas’s credits to the Langton’s Ant Project precede our tests. The optional comparison reads his pinned checker from an external checkout.

The [seven additions](studies/atlas-cohort/frontier6668-sources.csv) adapt Liam Welsh’s MIT-licensed Atlas certificates on the same terms as earlier batches. The [review](studies/atlas-cohort/REVIEW6668.md) describes the calculations, AI assistance and verification boundary.

## Rectangle delays and the frontier through lag 12,396

The [two primitive blank walks](studies/atlas-cohort/FINAL-R.md) use parameters and traces from Liam Welsh’s MIT-licensed [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6), which credits the Langton’s Ant Project for both highways. The [six additional panels](studies/atlas-cohort/frontier12396-sources.csv) adapt Welsh’s Atlas certificates on the same terms. The new proofs and original visualisation use the rectangle test as formulated by Tim McNamara. His optional archived checker remains external. The [review](studies/atlas-cohort/REVIEW12396.md) distinguishes these sources from the new test inputs and results, including the prior LLR literature.

## Last failures and the frontier through lag 24,504

The [gap survey](studies/atlas-cohort/gap-scan.csv) selects the literal spelling, full onset, lag and drift from [Turmite Highway Atlas, revision 538579e](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv), © 2026 Liam Welsh, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We selected 3,931 rows in increasing order of full onset plus twice the lag and computed the filtered conflict counts, gap counts and failure intervals. The [62-row work estimate](studies/atlas-cohort/short-62.csv) uses the same data and licence, adding replay sizes and geometry. See the [Atlas attribution and third-party scope](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/SOURCES.md). The [two additional propagation certificates](studies/atlas-cohort/frontier24504-sources.csv) adapt Welsh’s MIT-licensed Lean code. The [note](studies/atlas-cohort/LAST-FAILURE.md) and [review](studies/atlas-cohort/REVIEW24504.md) credit Tim McNamara’s criterion and prior experiments, the volunteer records and earlier work on the highways. His optional checker remains external.

## Short blank proofs and the completed prepared frontier

The [62 proof records](studies/atlas-cohort/short62-verified.csv), [explorer](studies/atlas-cohort/short62.html) and conditional [gap study](studies/atlas-cohort/GAP-TYPES.md) use Liam Welsh’s [Turmite Highway Atlas, revision 538579e](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) © 2026 Liam Welsh. The catalogue data are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), subject to the [Atlas terms and third-party credits](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/REUSE.md). Changes include selection, extra timing, profile and classification data, and visualisation. The [last two panels](studies/atlas-cohort/frontier35252-sources.csv) adapt the MIT-licensed certificates. The [review](studies/atlas-cohort/REVIEW35252.md) credits Tim McNamara’s translated-cycler and exact-footprint work. The optional decider comparison uses a separate local checkout.

## Short cohort extension, LR powers and boundary events

The [43 candidates](studies/atlas-cohort/next-43.csv), [38 proof exports](studies/atlas-cohort/short38-verified.csv) and [numerical follow-up](studies/atlas-cohort/next-30.csv) use the same MIT-licensed Atlas release and survey as the preceding short study. Preserve the Atlas record-level credits. The [scope note](studies/atlas-cohort/REVIEW50331648.md) distinguishes the catalogue data and Tim McNamara’s translated-cycler test and footprint work from the additional Lean results. External decider and Golly checks are independent validation. Neither program is bundled here.

## Two-cell boundary test and blank multiplier schedules

The [16 short paths](studies/atlas-cohort/short16-verified.csv), [rigid example](studies/atlas-cohort/rigid16-verified.csv) and [next selection](studies/atlas-cohort/next-19.csv) follow the same [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv). See [verification and credit](studies/atlas-cohort/REVIEW83886080.md) for the Langton’s Ant Project report of highway 600, McNamara’s rectangle criterion and the archived checker.

The [30 short paths](studies/atlas-cohort/short30-verified.csv), [rigid path](studies/atlas-cohort/rigid30-verified.csv) and [next selection](studies/atlas-cohort/next-17.csv) use the same [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv). The [review](studies/atlas-cohort/REVIEW75497472.md) identifies the Langton’s Ant Project records and the Atlas replays for the marked-corner and unequal-drift examples. Both use Tim McNamara’s translated-cycler rectangle criterion.

The [25 short paths](studies/atlas-cohort/short25-verified.csv), [rigid example](studies/atlas-cohort/rigid25-verified.csv), [gap-return example](studies/atlas-cohort/return60-verified.csv) and [next selection](studies/atlas-cohort/next-31.csv) use literal spellings and numerical targets from the same [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv). The [review](studies/atlas-cohort/REVIEW67108864.md) links the Langton’s Ant Project record and Tim McNamara’s original rectangle certificate. Lean supplies the interval and corner exports. The archived decider and Golly serve as optional external comparisons.

The [26 flexible](studies/atlas-cohort/short26-verified.csv), [rigid](studies/atlas-cohort/rigid-short-verified.csv) and [joint wrap](studies/atlas-cohort/wrap-cases-verified.csv) records, [wider search](studies/atlas-cohort/gap-blank.csv) and [next roster](studies/atlas-cohort/next-26.csv) use the same MIT-licensed [Turmite Highway Atlas at 538579e](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) and retain the literal words. See the source rows for historical attribution. The [review](studies/atlas-cohort/REVIEW58720256.md) distinguishes Tim McNamara’s translated-cycler criterion and the numerical comparison with his archived decider from the Lean proofs in this repository. The decider is an optional external check.

## Opposite corners and returning comparisons

The [new paths](studies/atlas-cohort/SHORT18.md) retain the Turmite Highway Atlas and Langton’s Ant Project credits. The [site theorem and opposite-corner examples](studies/atlas-cohort/OPPOSITE.md) concern Tim McNamara’s translated-cycler rectangle test. The [review](studies/atlas-cohort/REVIEW92274688.md) distinguishes earlier trajectory reports and numerical schedules from the new proofs. McNamara’s archived checker is used separately and is not bundled here.

## Checkpoint histories, drift lines and the first completed frontier replay

The [237-path census](studies/atlas-cohort/SHORT19.md) and [long control](studies/atlas-cohort/MEGA100.md) use the same pinned Atlas and the historical attributions in its rows. The [switch](studies/atlas-cohort/SWITCH-GUARD.md) and [interruption schedules](studies/atlas-cohort/LINES.md) analyse Tim McNamara’s translated-cycler test. The visit arguments use the chronological visit method of Atharva Jillhewar and McNamara’s multicolour extension. The [scope and checks](studies/atlas-cohort/REVIEW102375435.md) distinguish those sources from the proofs and numerical replays here.

## Exact counts at extreme sites and the 264-path study

The [new study](studies/atlas-cohort/RESULTS-SWITCH16.md) retains the same pinned Atlas, historical row credits and translated-cycler attribution. The [departure bound](docs/ExtremeVisits.md) and [turn-prefix criterion](docs/TurnPrefix.md) use the chronological visit ranks discussed above. [Review and evidence](studies/atlas-cohort/REVIEW-SWITCH16.md) distinguish the literal blank results from computations and from the conditional switch. The archived McNamara checker was run separately.

## Loss geometry and the 289-path study

The [27-site study](studies/atlas-cohort/SWITCH24.md), [25 additions](studies/atlas-cohort/SHORT508.md), [gain control](studies/atlas-cohort/GAIN-FORTY.md) and [period-172 pilot](studies/atlas-cohort/BRIDGE-TRIAL.md) retain the survey sources and historical credits above. We use Tim McNamara’s translated-cycler test and the visit method of Atharva Jillhewar and McNamara. The [scope note](studies/atlas-cohort/REVIEW-SWITCH24.md) distinguishes the Atlas predictions, separate decider comparison, geometry of first loss and formal results on changing the initial tape.

## Joint displacements and the 311-path study

The [32-site study](studies/atlas-cohort/SWITCH32.md), [phase choices](studies/atlas-cohort/SHORT700.md), [western records](studies/atlas-cohort/GAIN-FORTY-EIGHT.md) and [period-172 continuation](studies/atlas-cohort/PILOT-EIGHT.md) use the same pinned Atlas and historical credits. The distinction between the reached set of the walk and the translated-cycler rectangle test is important here. See the [scope note](studies/atlas-cohort/REVIEW-SWITCH32.md) for the role of Tim McNamara’s test, the visit-counting method of Atharva Jillhewar and McNamara, the separate numerical comparisons and the limits of the conclusions.

## The ray test and 331 paths

The [landing study](studies/atlas-cohort/SWITCH40.md), [sample](studies/atlas-cohort/SHORT-MILLION.md), [timed records](studies/atlas-cohort/GAIN-FIFTY-SIX.md) and [pilot](studies/atlas-cohort/PILOT-SIXTEEN.md) continue the same Atlas and TurmiteLean work. The [scope note](studies/atlas-cohort/REVIEW-SWITCH40.md) distinguishes the geometric test for loss of a historical extreme from Tim McNamara’s translated-cycler criterion, and keeps the existing attribution for visit classes, discoveries and certificates.

## Frontiers over intervals and 348 paths

The [two lifetime examples](studies/atlas-cohort/RESULTS-SWITCH48.md), [spatial period study](studies/atlas-cohort/SHORT1300.md), [gain-only extension](studies/atlas-cohort/GAIN-SIXTY-FOUR.md) and [aligned frames](studies/atlas-cohort/PILOT-TWENTY-FOUR.md) retain the survey sources and record-level credits above. See the [audit](studies/atlas-cohort/REVIEW-SWITCH48.md) for the distinction between maximum sites of a reached set and the translated rectangles of Tim McNamara’s test. The Atlas already reports spatial repetitions of undirected edge drawings. The spatial proofs concern visit multiplicity, the set of permitted initial phases and the set of forced sites.

For [the corner switch from blank](studies/atlas-cohort/RESULTS-SWITCH56.md), the Atlas already gives the literal period, displacement and first three clocks. Its [rule record](https://github.com/lcww1/turmite-highway-atlas/blob/15f7d81f283ca891c1e75425e85c9b7016f65b80/rules/15/LLLRLLRRLLLLRRR.md) credits the Langton’s Ant Project with an earlier equivalent traversal. We use Tim McNamara’s translated rectangle criterion and the earlier conditional [two-sided calculation](studies/atlas-cohort/OPPOSITE.md). See [scope and verification](studies/atlas-cohort/REVIEW-SWITCH56.md). The [short cases](studies/atlas-cohort/SHORT1600.md), [gain-only control](studies/atlas-cohort/GAIN-SEVENTY-TWO.md) and [frame study](studies/atlas-cohort/PILOT-THIRTY-TWO.md) retain the same source and record credits as their predecessors.

The [five simultaneous interruptions](studies/atlas-cohort/RESULTS-FIVE.md) use the [Atlas record for LRLRRLRRLRRLRLL](https://github.com/lcww1/turmite-highway-atlas/blob/7e28d9014666872bacf8088e2a4939e0854f5dce/rules/15/LRLRRLRRLRRLRLL.md). It identifies Langton’s Ant Project volunteer rule 26,917 as the whole-word mirror. Our earlier [blank certificate](studies/atlas-cohort/ShortMillion/LRLRRLRRLRRLRLL.lean) already verifies the three onset times and first passing rectangle. We use Tim McNamara’s translated rectangle criterion. The [survey](studies/atlas-cohort/REVIEW-SWITCH56.md) predicted the peak. The new results give an all-lag proof, the unique common witness and its history. The [385 paths](studies/atlas-cohort/SHORT2000.md), [LLRRLLR proof](studies/atlas-cohort/GAIN-FINISH.md) and [period-172 control](studies/atlas-cohort/PILOT-FORTY.md) retain the same Atlas and upstream credits.

## Initial waits and simultaneous interruptions

The [period-172 example](studies/atlas-cohort/RESULTS-TEN.md) uses the [Atlas record for LLRRRLLRLRLLLRR](https://github.com/lcww1/turmite-highway-atlas/blob/7e28d9014666872bacf8088e2a4939e0854f5dce/rules/15/LLRRRLLRLRLLLRR.md). The Langton’s Ant Project reported the literal rule as 25,244. The period, displacement and initial three clocks are in the Atlas. The rectangle test follows Tim McNamara’s [protocol](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25). The earlier [shared-cell survey](studies/atlas-cohort/SHARED.md) predicted the ten-way peak. The [403 paths](studies/atlas-cohort/SAMPLE403.md), [two large periods](studies/atlas-cohort/SHORT2500WIDE.md) and [separate control](studies/atlas-cohort/PILOT-FORTY-EIGHT.md) continue the same Atlas and TurmiteLean programme. The [residue lemma](docs/VisitResidues.md) uses full-displacement classes as credited to Jillhewar and McNamara above.

The [initial-wait comparison](studies/atlas-cohort/WAITS.md) extends that numerical survey. For `LRLRLRRLLRRRL`, the [Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/7e28d9014666872bacf8088e2a4939e0854f5dce/rules/13/LRLRLRRLLRRRL.md) credits the [Langton’s Ant Project](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4501&fields=1023) with the whole-word mirror, volunteer 4,501 and highway 391. The Lean statement about the 25-way peak assumes the entrance. See the [13 new blank paths](studies/atlas-cohort/SHORT3000.md#attribution) and [two grouped examples](studies/atlas-cohort/GROUPED.md#attribution) for their earlier records. We use McNamara’s rectangle test and the work of Jillhewar and McNamara on full-displacement classes. The [new period criterion](TurmiteInterop/ResidueProbe.lean) uses unequal residues to exclude candidate spatial periods.
