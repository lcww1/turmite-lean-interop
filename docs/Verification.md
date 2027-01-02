# Reproducing the checks

## Continuous integration

The three badges on `main` describe separate checks of the combined tree. The [v0.2.0 tag run](https://github.com/lcww1/turmite-lean-interop/actions/runs/52757010342) records the slim release at [b30188f](https://github.com/lcww1/turmite-lean-interop/commit/b30188f94a4c303542e478921e7437d48e3c6e85).

| Workflow | Scope |
| --- | --- |
| [Library](../.github/workflows/library.yml) | Clean Linux Comparator, current library, axiom audits, fresh kernel replay, downstream client and original-source build |
| [Packet](../.github/workflows/packet.yml) | Offline [busy-ant tests](BusyAnt.md) in the checkout, then [29 frozen inputs](../PACKET.md), manifest, report comparison and tests from a newly built ZIP. Python only |
| [Research](../.github/workflows/check.yml) | Diagonal and primitive proofs, Atlas and long research jobs. Choose full on manual dispatch for extended bridge checks |

Library and Packet run on pushes to `main`, pull requests and manual dispatch.
Library always checks the root tests, including proof-only updates. Its 300-minute
budget covers the cumulative fresh replay. The job summary separates the time
spent building the root package from the time spent replaying the test closure.

Research uses the same path exclusions on pushes to main and on pull requests.
Changes confined to the top-level `Tests` modules, their verification driver
and listed documentation can skip Research. Changes to production modules,
shared audit helpers, toolchains and studies still trigger it. Check the tested
revision before relying on a badge. A timeout or cancellation leaves work unresolved.

### Choosing a run

Use the separate [smoke workflow](../.github/workflows/atlas-smoke.yml) to test
handoff and partition logic without installing Lean. When dispatching Research,
choose a scope explicitly for expensive work. Manual Research runs share one
queue across branches. Automatic checks use separate groups. Keep one active
revision per trial series and inspect existing runs before dispatching.

| Scope | Work |
| --- | --- |
| `smoke` (default) | Offline handoff and ledger tests only |
| `ledger` | All proof producers and their prerequisites, stage coverage and ledger assembly |
| `independent` | Non-ledger studies, including extended bridge probes and all four quarters |
| `full` | Ledger and independent studies, including all manual bridge work |

Push and PR runs include the complete ledger and the normal independent studies.
Only a full manual run includes both the ledger and the extended bridge checks.
A smoke result cannot stand in for either. For a release, run the full audit on
the candidate revision.

### Staged Research checks

The [Research workflow](../.github/workflows/check.yml) builds the following
cumulative proofs on Ubuntu 24.04. Independent jobs can start their replay
blocks or rows as soon as a runner is available.

| Chain | Ordered stages |
| --- | --- |
| Short walks | Short16 and its exporter → shared Short19 build → Short350 and gap check → Short508 → Short700 → ShortMillion → Short1300 → Short1600 → Short2000 → Short2500 → Short3000 → Short3500 → Short4000 |
| Gain | GainSixteen → GainTwentyFour and GainThirtyTwo → GainForty and GainFortyEight → GainFiftySix and GainSixtyFour → GainSeventyTwo and GainFinish |
| Switch | Switch16 → Switch24 → Switch32 → Switch40 → Switch48 → Switch56 |
| Atlas | Seven prefix stages through lag 35,252 → controls through 56, 72, 88 and 100 million moves → schedule through 72 million |

`short19-base` publishes the 237-path theorem and builds `TurmiteInterop.Corner`
for Gap328's `Bridge172.Separation` import. Both `short19` and `short350`
use that build. The former still runs the pilot, combined census, rigid
control and reader, and publishes both Short19 exports. A failing rigid
control fails coverage and blocks the ledger even if Short350 succeeds.

| Independent job | Prepared proofs | Joined with | Consumer |
| --- | --- | --- | --- |
| `prepare-short19` | Short18 and Short19 rows, Short19 choices | Short16 | `short19-base` |
| `prepare-rigid19` | Separate rigid control and prefix | Shared Short19 | `short19` |
| `prepare-short350` | Short350 rows and Gap328 | Shared Short19 | `short350` |
| `prepare-short700` | Short508 and Short700 rows, Short700 profile | Short350 | `short508` |
| `prepare-gain32` | 516 GainTwentyFour and 514 GainThirtyTwo blocks | GainSixteen | `gain32` |
| `prepare-gain48` | 524 GainForty and 556 GainFortyEight blocks, plus Stages | GainThirtyTwo | `gain48` |

The Short508 handoff carries the prepared Short700 rows and profile.
Short700 checks those targets again on receipt. The original pilots,
combined censuses, gap checks and typed readers still run. GainFortyEight
keeps its cumulative guard, eligibility, assembly and numerical checks.
The preparation jobs never publish ledger evidence.

The `atlas-coverage` gate requires all 20 original Short, Gain and Switch
stages, the shared Short19 build and all six preparation jobs. The ledger
separately requires its 26 original producers. Automatic runs and the
manual `ledger` and `full` scopes require all these checks.

Each cumulative producer [packages](../scripts/atlas_build.py) Lake build
directories for Interop, PowerTransfer and AtlasCohort. Each preparation
job packages only its assigned Atlas modules. The cumulative build owns
all shared dependencies. Consumers check both digests and the repository,
run, commit, producer, platform and Lean version. They reject duplicate
paths and unassigned modules before extraction into clean directories.
`lake --rehash --no-build build` must accept the prerequisite and every
prepared target before the original audits can run.

Artifacts expire after two days. A retry can use the successful prerequisite from
an earlier attempt of the same run. If it is missing or has expired, rerun the producer
and its dependants. Never substitute an artifact from another run.
Run `python3 -B scripts/test_atlas_build.py -v` from the repository root for offline tests.

### Atlas ledger assembly

The staged workflow preserves the direct Atlas verification sequence through
lag 35,252, the longer controls and the typed schedule through 72 million moves. Consecutive proof jobs
use the Lake handoff described above. The ledger job requires 26 producers,
including the extended Short, Gain and Switch chains.

[The partition](../scripts/atlas_ledger.py) assigns every one of the 42 original
Lake targets and 83 exporter commands to a job. The shared audit runner records
stdout for the assigned calls. The Ten, Gain and Switch proofs need three
additional export calls. Producers run Lake with rebuilding disabled for the
assigned roots before publishing a data bundle. The Short16.Emit formatter
is an explicit prerequisite where needed. The final job installs no Lean
toolchain and receives no build directories.

Each data bundle has an independent digest from its successful job. The final
job checks the repository, commit, workflow run and attempt, toolchain, survey,
source, command arguments, counts and bytes. It uses the same ledger and tracker
code as the direct command. Missing producers fail the full ledger. Data bundles
expire after seven days. A full ledger retry requires all its producers in
the same attempt, even if a Lake prerequisite from a prior attempt is available.

Run `python3 -B scripts/test_atlas_ledger.py -v` for the partition and negative
tests. Set `TEST_ATLAS_COHORT=1` to test the two real census exports after
building Cohort. For the Covers release only, point `ATLAS_REFERENCE_OUTPUT`
at a directory containing `atlas-progress.csv` and `atlas-viewer/` to check the
pre-split ledger and every tracker path and byte. The migration PR runs that
comparison after the plan checks. The reference hashes are specific to this
release. Recheck the direct command independently before changing a reference.

## Build the standalone packet

From the combined checkout, use Python 3.9 or newer. Choose a fresh output directory.

```sh
python3 -B scripts/build_packet.py ../packet-out
cd ../packet-out
shasum -a 256 -c literal-square-draft-2.zip.sha256
python3 -m zipfile -e literal-square-draft-2.zip .
cd literal-square-draft-2
python3 -B scripts/test_certificate.py
python3 -B scripts/test_packet.py
python3 -B scripts/reports.py > reference.jsonl
python3 -B scripts/reports.py --compare reference.jsonl
```

The [builder](../scripts/build_packet.py) checks the frozen manifest, all input hashes,
the reader, its regression suite and the LLRR instance. It uses an explicit file list,
fixed timestamps and stored ZIP entries. [PACKET.md](../PACKET.md) becomes the archive
README. Packet CI compares two builds and tests a clean extraction. Its temporary
review artifact contains the ZIP and checksum. The workflow creates no tag or release.

## Library and consumer

Use [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. The check scripts use only the Python standard library. The combined checkout uses the Lake version label `0.2.0-research`. Pin a commit for studies or use [v0.2.0](../README.md#import-from-another-project) for the slim library. The main project pins Lean 4.37.1 and has no external Lake dependencies. Allow elan to download the toolchain on first use. Run commands from the repository root.

```sh
lake build
python3 scripts/verify.py
```

The default targets are the library, `Solution` and `Tests`. The verifier elaborates the standalone challenge in a temporary directory with only the toolchain pin. It checks that model definitions match, that the named targets agree across metadata and configuration, and that the solution sources exclude proof placeholders. It asks Lean for the axioms of each main theorem and selected helpers. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. Then it replays the library and test modules with `leanchecker` and builds both [the client](../examples/Client.lean) and the README snippet in a new Lake project.

For a fuller replay use `python3 scripts/verify.py --fresh`. This asks `leanchecker` to start fresh on the test module's import closure. To test the public Git dependency instead of using a local path for the consumer, run

```sh
python3 scripts/verify.py --git https://github.com/lcww1/turmite-lean-interop.git --rev v0.2.0
```

The verifier prints the resolved dependency commit. A full 40-character SHA may replace the tag to enforce an exact pin. This option affects the consumer only. The other checks run on the current checkout.

## Diagonal highway study

The [research note](../studies/diagonal-highways/) on the main branch has a separate Lake project. Its manifest pins the public v0.1.0 library so changes to the root package cannot silently change the study's assumptions. From a checkout containing the study, run

```sh
cd studies/diagonal-highways/proofs
python3 -B scripts/verify.py --fresh
```

The [research workflow](../.github/workflows/check.yml) runs this replay in the studies job. The study has its own [source checks and proof audit](../studies/diagonal-highways/proofs/SOURCES.md). The Comparator targets below cover the six library statements only.

## Primitive LLR and general classification

In this checkout run `python3 -B studies/primitive-highways/verify.py`. The [new project](../studies/primitive-highways/) uses path dependencies to test the current library and reuses the earlier study's checked geometry. It runs the Lean rotation test on the derived Atlas table, audits selected theorem dependencies on axioms and freshly replays the entire `Primitive` import closure. [Survey reproduction](../studies/primitive-highways/survey/) separately checks the empirical inputs. The six original Comparator targets are unchanged.

## Atlas cohort

### All 1,662 losses and the 437-path sample

Start with the [short note](../studies/atlas-cohort/RESULTS-COVERS.md). Work in `studies/atlas-cohort` using the pinned toolchain. Set `ATLAS_DATA` to the data directory of [Atlas revision 538579e](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data). Set `OUT` to a fresh output directory outside the repository.

```sh
export LEAN_NUM_THREADS=1
python3 -Bu verify_loss1662.py --input --replay
python3 -B covers.py --output "$OUT/covers.html"
python3 -Bu verify_loss_pilot.py --input --replay
python3 -Bu verify_short4000.py --pilot
python3 -Bu verify_short4000.py
python3 -Bu verify_next_length.py
python3 -Bu verify_pilot_seventy_two.py
python3 -Bu verify_schedule_seventy_two.py
python3 -B scan_spatial437.py --atlas "$ATLAS_DATA" --full | cmp - spatial437.csv
python3 -B explore_4000.py --output "$OUT/paths437.html"
python3 -Bu verify_sample437.py --replay --reader "$OUT/paths437.html"
```

The first command checks the conditional classification independently of the new long replays. The Python and C++ input checks do not prove the proposed entrance. See [the proof](../studies/atlas-cohort/LOSS1662.md) for the exact hypotheses. The [blank pilot](../studies/atlas-cohort/LOSS-PILOT.md) targets a different rule. The sample and schedule commands require the earlier study libraries. To include the companion pages and downloads, generate the entire tracker with `python3 -B progress.py "$OUT/progress.csv" --tracker "$OUT/viewer"`. Regenerate the forecast with `python3 -B plan_after4000.py "$OUT/progress.csv" | cmp - next-4500000.csv`.

### The first minimum-cover survey and 427 blank walks

See the [earlier note](../studies/atlas-cohort/RESULTS-LOSS.md) and the [proof of comparison minima](VisitResidues.md). Run `lake build Tests.ComparisonCost` from the repository root. The following commands run in `studies/atlas-cohort`. The two marked entrances remain hypotheses in Lean. The input checks simulate them independently from blank. The cover scan uses the previous numerical schedule and rechecks the proposed removals.

```sh
export LEAN_NUM_THREADS=1
python3 -Bu verify_loss260.py --input --replay
python3 -Bu verify_two_wait.py --input --replay
python3 -B scan_wait_covers.py --direct
python3 -B loss260.py --output loss260.html
python3 -B cost_view.py --output minima.html
```

The new blank proofs and the period-172 prefix need substantial computation and storage. See the [short proofs](../studies/atlas-cohort/SHORT3500.md), [residue costs](../studies/atlas-cohort/BY-LENGTH.md), [sampling experiment](../studies/atlas-cohort/PILOT-SIXTY-FOUR.md) and [mature timings](../studies/atlas-cohort/MATURE.md). For the numerical spatial comparison, set `ATLAS_DATA` to the [pinned directory](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data). Omit `--full` to reuse the preceding 418 results.

```sh
export LEAN_NUM_THREADS=1
python3 -Bu verify_short3500.py --pilot
python3 -Bu verify_short3500.py
python3 -Bu verify_by_length.py
python3 -B scan_spatial427.py --atlas "$ATLAS_DATA" --full | cmp - spatial427.csv
python3 -B explore_3500.py --output paths427.html
python3 -Bu verify_sample427.py --replay --reader paths427.html
python3 -Bu verify_pilot_sixty_four.py
python3 -Bu verify_schedule_sixty_four.py
```

### Previous snapshot and wait tests

For [the residue criterion](VisitResidues.md), run `lake build Tests.ResidueProbe` from the repository root. The [short note](../studies/atlas-cohort/RESULTS-WAITS.md) distinguishes the blank proofs, conditional results and computational comparisons. In `studies/atlas-cohort`, these smaller checks can be run separately.

```sh
export LEAN_NUM_THREADS=1
python3 -B test_optimise_residues.py
python3 -B scan_waits.py --direct
python3 -B waits.py --output waits.html
python3 -Bu verify_peak25.py --input --replay
```

The next checks import long histories. They can take hours and require substantial disk space. For the control, see the [pilot instructions](../studies/atlas-cohort/PILOT-FIFTY-SIX.md). With `ATLAS_DATA` set to the [pinned data directory](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data), the spatial and residue commands also compare against the original records.

```sh
export LEAN_NUM_THREADS=1
python3 -Bu verify_short3000.py --pilot
python3 -Bu verify_short3000.py
python3 -Bu verify_grouped.py
python3 -B optimise_residues.py --atlas "$ATLAS_DATA"
python3 -B price_length.py --atlas "$ATLAS_DATA"
python3 -B residue_view.py --output residues.html
python3 -B scan_spatial418.py --atlas "$ATLAS_DATA" | cmp - spatial418.csv
python3 -B explore_3000.py --output paths418.html
python3 -Bu verify_sample418.py --replay --reader paths418.html
```

The [aggregate check](../studies/atlas-cohort/verify_sample418.py) compares the 418-row Lean export with individual receipts, selections and the reader. It checks the overlap intervals at period 224, the exact 272 partial losses at period 610 and the conditional lists of 39 and 22 comparisons. Its replay option checks new joins against their compiled imports. Use the individual study verifiers to audit those imports.

The small [snapshot theorem](VisitResidues.md) can be checked from the root with `lake build Tests.VisitResidues`. For [ten simultaneous interruptions](../studies/atlas-cohort/TEN.md), [403 walks](../studies/atlas-cohort/SAMPLE403.md) and the [independent control](../studies/atlas-cohort/PILOT-FORTY-EIGHT.md), run these commands in `studies/atlas-cohort`. The three studies can be built separately. Choose the targets relevant to your question. Full cold builds can take hours and require substantial disk space.

```sh
export LEAN_NUM_THREADS=1
python3 -Bu verify_ten.py --replay
python3 -B ten.py --output ten.html

python3 -Bu verify_short2500.py --combined
python3 -Bu verify_short2500wide.py
python3 -B explore_2500.py --output paths403.html
python3 -Bu verify_sample400.py --reader paths403.html
python3 -Bu verify_sample403.py --replay --reader paths403.html

python3 -Bu verify_pilot_forty_eight.py --forecast
python3 -Bu verify_schedule_forty_eight.py
```

For the [five simultaneous interruptions](../studies/atlas-cohort/FIVE.md), run `lake build Tests.Interruptions` at the repository root. Then run these commands in `studies/atlas-cohort`. The core proof does not require the optional second pass to date the visits.

```sh
python3 -Bu verify_five.py --replay
python3 -Bu five.py --output five.html
python3 -Bu explore_2000.py --output paths385.html
python3 -B scan_shared.py
python3 -B contrast_ten.py
```

The last two commands check a numerical comparison. See the [scope of the shared-site test](../studies/atlas-cohort/SHARED.md). For the optional histories, [17 further blank walks](../studies/atlas-cohort/SHORT2000.md), [completed LLRRLLR proof](../studies/atlas-cohort/GAIN-FINISH.md), [period-172 prefix](../studies/atlas-cohort/PILOT-FORTY.md) and the schedule, use the following in the same directory. These targets include long replays and can take hours on a clean checkout.

```sh
LEAN_NUM_THREADS=1 python3 -Bu verify_five.py --history --replay
python3 -Bu verify_short2000.py --pilot
python3 -Bu verify_short2000.py --combined
python3 -Bu verify_sample385.py --output paths385.html
python3 -Bu verify_gain_finish.py
python3 -Bu verify_pilot_forty.py --forecast
python3 -Bu verify_schedule_forty.py
```

Run `python3 -B studies/atlas-cohort/verify.py --fresh` for the [3,171-row census and rigid control](../studies/atlas-cohort/). This optional study verifies the pinned certificate sources, regenerates witness files in memory, checks the formal list against the survey and audits 114 named declarations. The [programme tracker](../studies/atlas-cohort/PROGRESS.md) distinguishes the verified cohort from the remaining survey predictions.

The [conditional frontier study](../studies/atlas-cohort/FRONTIER.md) has a separate verifier. Run `python3 -B studies/atlas-cohort/verify_frontier.py --fresh --replay` for all 20 proofs and two numerical blank walks. Substitute `--all-replays` for `--replay` to rerun all 20 walks. The numerical checks do not discharge Lean hypotheses.

For [126 additional frontier cases and the segmented replay examples](../studies/atlas-cohort/SHORT.md), run `python3 -B studies/atlas-cohort/verify_short.py --fresh --replay`. This checks all prefix and complete replay proofs and repeats the two shortest numerical walks. To rerun the whole numerical batch, replace `--replay` with `--all-replays`.

For the [171 cases through lag 256](../studies/atlas-cohort/FRONTIER256.md), run `python3 -B studies/atlas-cohort/verify_256.py --fresh --replay`. Its fresh replay includes the 126 earlier prefix proofs. The same numerical options apply. Run `python3 -B studies/atlas-cohort/verify_sparse.py --fresh` for the [tiled proofs of both complete examples](../studies/atlas-cohort/SPARSE.md). The benchmark has a separate command and no timing threshold.

For [135 further panels and the 432 proved prefixes](../studies/atlas-cohort/FRONTIER320.md), run `python3 -B studies/atlas-cohort/verify_320.py --fresh --replay`. The fresh replay includes the earlier dense proofs, the moving extensions and the tile counts. Run `python3 -B studies/atlas-cohort/verify_moving.py --fresh` for both complete moving walks, adversarial tests and the 4,096-move example. The [timings](../studies/atlas-cohort/MOVING.md) are separate experiments.

For the [106 additional rules through lag 420](../studies/atlas-cohort/FRONTIER420.md), run `python3 -B studies/atlas-cohort/verify_420.py --fresh --replay`. This checks the 538-entry schedule, reconstructs 473 snapshots for comparison and replays the full proof closure. For the [16,384-step continuation and adversarial examples](../studies/atlas-cohort/PATCH.md), run `python3 -B studies/atlas-cohort/verify_patch.py --fresh` separately. The full 420 replay already includes their proofs. The patch script also audits each segment by name.

For [the 77 further panels through lag 576](../studies/atlas-cohort/FRONTIER576.md), run `python3 -B studies/atlas-cohort/verify_576.py --fresh --replay`. This checks the 615 prefixes, both groupings of the period, the checkpoint planner and the 32,768-step walk. It also replays the earlier frontier batches. Run `python3 -B studies/atlas-cohort/verify_reuse.py` for the [shared tile experiment](../studies/atlas-cohort/REUSE.md) and negative tests. The full numerical walks are optional and separate from kernel checking.

For [55 additional panels through lag 726](../studies/atlas-cohort/FRONTIER726.md), run `python3 -B studies/atlas-cohort/verify_726.py --replay`. It checks 670 scheduled prefixes and compiles the [local replay example](LocalReplay.md). Run `python3 -B studies/atlas-cohort/verify_continue.py` to reconstruct all 129 control snapshots. The [local study](../studies/atlas-cohort/LOCAL.md) gives commands for the searches and timings.

For [45 additional panels through lag 876](../studies/atlas-cohort/FRONTIER876.md), run `python3 -B studies/atlas-cohort/verify_876.py --replay`. It checks the 715 scheduled prefixes, reconstructs the new 1,440 complete snapshots and checks the 1,568 local translations. It also compiles the [interval example](IntervalReplay.md). Run `python3 -B studies/atlas-cohort/verify_double.py` for the separate reconstruction of the 131,072-move control. See [reuse inside intervals](../studies/atlas-cohort/INTERVALS.md) for timing commands.

For the [35 panels through lag 1,124](../studies/atlas-cohort/FRONTIER1124.md), run `python3 -B studies/atlas-cohort/verify_1124.py --replay`. It checks 750 prefix lengths, 2,240 new snapshots, both frequent-source plans for lag 1,112 and all six benchmark words. Replace `--replay` with `--all-replays` to simulate all 35 entrances. Run `python3 -B studies/atlas-cohort/verify_quad.py` for independent reconstruction of the [262,144-move control](../studies/atlas-cohort/QUAD.md) and `python3 -B studies/atlas-cohort/benchmark_frequent.py` to check the [benchmark](../studies/atlas-cohort/FREQUENT.md) inputs and report.

For [31 through lag 1,296](../studies/atlas-cohort/FRONTIER1296.md), run `python3 -B studies/atlas-cohort/verify_1296.py --replay`. The verifier checks 781 schedule lengths, 1,023 new snapshots and all 62 offset lists. Use `--all-replays` in place of `--replay` to simulate all 31 entrances. From `studies/atlas-cohort`, run `python3 -B verify_octa.py` for the [524,288-move proof](../studies/atlas-cohort/OCTA.md), `python3 -B benchmark_spacing.py` for the [recorded timings](../studies/atlas-cohort/SPACING.md) and `python3 -B verify_spacing.py` to attach each of the five benchmark proofs to the same blank walk.

For the [24 through lag 1,662](../studies/atlas-cohort/FRONTIER1662.md), run `python3 -B studies/atlas-cohort/verify_1662.py --replay`. The verifier checks all 805 prefix lengths, 1,560 new snapshots and 360 phase thresholds. Use `--all-replays` to simulate all 24 entrances. The [proof from blank for LLLLLLLLRRR](../studies/atlas-cohort/ELEVEN.md) has a separate check, `python3 -B studies/atlas-cohort/verify_eleven.py --fresh`. The optional upstream checker is independent of the Lean proof.

In `studies/atlas-cohort` use `python3 -B verify_mega.py` for the [million-move control](../studies/atlas-cohort/MEGA.md), `python3 -B benchmark_cross.py` for the [cross-rule measurements](../studies/atlas-cohort/CROSS.md) and `python3 -B verify_cross.py` to attach all nine proof variants to their checked blank walks.

For the [19 through lag 2,060](../studies/atlas-cohort/FRONTIER2060.md), run `python3 -B studies/atlas-cohort/verify_2060.py --replay`. The fresh replay through 3,048 includes these prefix proofs. The audit checks 824 prefix lengths, 2,451 new snapshots and 281 phase limits. Use `--all-replays` to simulate all 19 entrances. In `studies/atlas-cohort` run `python3 -B verify_mega2.py` for the [long control](../studies/atlas-cohort/MEGA2.md), `python3 -B benchmark_modules.py` for the [timing table](../studies/atlas-cohort/MODULES.md) and `python3 -B verify_modules.py` for its proof variants.

For the [four-onset result](../studies/atlas-cohort/TWELVE.md) in that same directory, run `python3 -B verify_twelve.py` followed by `python3 -B verify_twelve_all.py --fresh`. The latter includes the fixed-lag proof, [unrestricted onset theorem](../studies/atlas-cohort/TWELVE-ALL.md) and both rectangle size questions. The optional comparison with McNamara’s original checker runs separately.

For the [shared rectangle at 259](../studies/atlas-cohort/PAIR259.md) and the [corner obstruction](../studies/atlas-cohort/CORNER.md), run the following from `studies/atlas-cohort`.

```sh
python3 -B verify_pair259.py
python3 -B verify_pair_all.py --fresh
```

The first check compares both blank walks with an independent simulation. The second replays the [unrestricted onset and minimum rectangle proofs](../studies/atlas-cohort/PAIR-ALL.md), including their dependencies. The optional check of McNamara’s sampled mirror witnesses is separate.

For the [14 cases through lag 3,048](../studies/atlas-cohort/FRONTIER3048.md), the [extended control](../studies/atlas-cohort/MEGA4.md) and the [incremental benchmark](../studies/atlas-cohort/INCREMENTAL.md), run these commands from the same directory.

```sh
python3 -B verify_mega4.py
python3 -B verify_3048.py --replay
python3 -B benchmark_incremental.py
python3 -B verify_incremental.py
```

The first command checks the 4,194,304-move control and five frame changes. The cumulative check covers 838 prefix lengths, 3,598 new snapshots, one transferred opening and 206 phase limits. It simulates the two shortest new entrances. Replace `--replay` with `--all-replays` to simulate all 14. The last two commands audit the recorded measurements and verify that all nine proof variants reach the same state at move 557,056. CI imposes no timing threshold.

To verify the [four onset times with drift (2, 2)](../studies/atlas-cohort/THIRTEEN.md) run both commands from `studies/atlas-cohort`.

```sh
python3 -B verify_thirteen.py --fresh
python3 -B verify_thirteen_all.py --fresh
```

The first checks the blank walk against an independent simulation, then checks the mirror rule on 1,023 board sizes. To compare the archived census and run Tim McNamara’s rectangle checker, add `--mcnamara /path/to/turmite-autoresearch` to the first command with the [pinned revision](../studies/atlas-cohort/THIRTEEN.md#attribution-and-checks) available locally. The second verifies the [unrestricted lag and rectangle results](../studies/atlas-cohort/THIRTEEN-ALL.md).

For the [11 cases through lag 3,884](../studies/atlas-cohort/FRONTIER3884.md), run these commands in the same directory.

```sh
python3 -B verify_repack.py
python3 -B verify_mega8.py
python3 -B verify_3884.py --replay --fresh
```

The first attaches [three repacking proofs](../studies/atlas-cohort/REPACK.md) to the same state at 4,194,304 moves. The second independently checks 8,204 snapshots for the [8,388,608-move control](../studies/atlas-cohort/MEGA8.md). Add `--workers 4` to the second command for concurrent snapshot checks if memory permits. The last checks 849 prefix lengths, 5,643 new snapshots, four transferred openings and 165 phase limits. It simulates the two shortest new entrances. Replace `--replay` with `--all-replays` to simulate all 11. Neither simulation discharges a Lean entrance hypothesis. The `--fresh` flag on the final command replays `Frontier3884.Verified` with its dependencies, including `Mega8` and all earlier prefix batches.

For [LᵏR](../studies/atlas-cohort/SINGLE-RIGHT.md), the [seven cases through lag 6,668](../studies/atlas-cohort/FRONTIER6668.md), the [longer walk](../studies/atlas-cohort/MEGA16.md) and the [balanced replication](../studies/atlas-cohort/BALANCE.md), run from `studies/atlas-cohort` as follows. The family check works independently of the large replay campaigns.

```sh
python3 -B verify_single_right.py --fresh
python3 -B verify_mega16.py
python3 -B verify_fit16.py
python3 -B verify_6668.py --replay --fresh
python3 -B verify_balance.py
python3 -B benchmark_balance.py
python3 -B progress.py /new/path/ledger.csv --tracker /new/path/view
```

The family command checks 70 declarations, 28 examples, both new survey exports and independent trajectories through exponent 128. Add `--mcnamara CHECKOUT` with the same pinned Git object as the 13-letter check to run the original checker on 2,628 new starts. The 6,668 replay includes the preceding campaigns and 16,777,216-move proof in its import closure. Replace `--replay` with `--all-replays` to simulate all seven entrances. The scheduled prefixes leave the entrances conditional.

The [frame theorem](../studies/atlas-cohort/Balance/Sixteen.lean) characterises even partially filled tiles at the new endpoint. To build and replay the three actual benchmark layouts at both earlier clocks, add `--layouts all` to `verify_balance.py`. The default benchmark command validates the two stored sessions. Use fresh destination names for the ledger and tracker.

For [the final-R pair and LLR](../studies/atlas-cohort/FINAL-R.md), the [six cases through lag 12,396](../studies/atlas-cohort/FRONTIER12396.md), the [long control](../studies/atlas-cohort/MEGA24.md) and the [spacing benchmark](../studies/atlas-cohort/LONG-SPACING.md), run the following from `studies/atlas-cohort`.

```sh
python3 -B verify_final_r.py --fresh
python3 -B verify_mega24.py
python3 -B verify_12396.py --replay
python3 -B verify_long_spacing.py
lake env leanchecker --verbose LongSpacing
python3 -B benchmark_long_spacing.py
```

The pair can be checked separately from the large prefix builds. For an optional comparison of 2,946 fresh inputs on the original decider, add `--mcnamara CHECKOUT` to the first command. The pinned revision is the same as for the earlier comparisons. The 12,396 verifier's `--fresh` covers the cumulative schedule, including the 25,165,824-move control. The [frontier note](../studies/atlas-cohort/FRONTIER12396.md) distinguishes the default replay sample from a rerun of all six numerical entrances. Use new output paths for the ledger and tracker.

### Last failures and the frontier through 24,504

The [gap study](../studies/atlas-cohort/LAST-FAILURE.md) can run independently of the large frontier builds. In `studies/atlas-cohort`, check it with the first command. Omit `--scan` to skip the full numerical scan while keeping the 21 direct cross-checks. Optional inputs are documented in the [review](../studies/atlas-cohort/REVIEW24504.md). The remaining commands check the [long control](../studies/atlas-cohort/MEGA32.md), [two panels](../studies/atlas-cohort/FRONTIER24504.md), [checkpoint pilot](../studies/atlas-cohort/EXIT-SPACING.md) and ledger. The cumulative fresh replay is expensive and includes the earlier frontier batches.

```sh
python3 -B verify_gaps.py --fresh --scan
python3 -B verify_mega32.py
python3 -B verify_24504.py --replay --fresh
python3 -B verify_exit_spacing.py
python3 -B benchmark_exit_spacing.py
```

### The 62 blank proofs and complete prepared frontier

In `studies/atlas-cohort`, the first two commands check the [pilot and full short study](../studies/atlas-cohort/SHORT62.md) independently of the large frontier. Use the [review](../studies/atlas-cohort/REVIEW35252.md) for optional Atlas and McNamara comparisons. The third checks the [conditional multiplier laws](../studies/atlas-cohort/GAP-TYPES.md).

```sh
python3 -B verify_short62.py --pilot
python3 -B verify_short62.py --fresh
python3 -B verify_gap_types.py --numerical --fresh
```

The [41,943,040-move control](../studies/atlas-cohort/MEGA40.md) and [886 prepared paths](../studies/atlas-cohort/FRONTIER35252.md) need substantial time and disk. Run the ledger commands with new destinations.

```sh
python3 -B verify_mega40.py
python3 -B benchmark_mega40.py
python3 -B verify_35252.py --replay --fresh
```

### The next 38 blank proofs and the 50,331,648-move control

In `studies/atlas-cohort`, the [first 22](../studies/atlas-cohort/Short38/Pilot.lean) and the [combined sample](../studies/atlas-cohort/SHORT38.md) build independently of the long control. For the 100-case explorer choose a writable destination. The optional wider scan repeats about 10.6 billion moves.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_short38.py --pilot
python3 -B verify_short38.py --fresh
python3 -B explore_hundred.py --output /new/path/hundred.html
python3 -B verify_lr_powers.py --fresh
python3 -B verify_gap_return.py --numerical --fresh
python3 -B verify_wrap.py --scan
python3 -B verify_mega48.py --handoff-only --fresh
```

### Two changing edges and the 58,720,256-move control

Start with the [14-word pilot](../studies/atlas-cohort/Short26/Pilot.lean). The full [26-word audit](../studies/atlas-cohort/SHORT26.md) includes the separate rigid example. The [two-cell theorem](../studies/atlas-cohort/WrapCases/Boundary.lean) and the [multiplier theorem](../studies/atlas-cohort/GapBlank/Cutoff.lean) can be imported on their own.

```sh
export LEAN_NUM_THREADS=1
lake build WrapCases.Boundary GapBlank.Cutoff
python3 -B verify_short26.py --pilot
python3 -B verify_short26.py
python3 -B verify_wrap_cases.py
python3 -B verify_short26.py --combined
python3 -B explore_more.py --output /new/path/paths128.html
python3 -B verify_gap_blank.py --fresh --numerical --scan
python3 -B verify_mega56.py --handoff-only --fresh
python3 -B verify_mega56_handoff.py
```

### The corner switch from blank

For the [two-row theorem](CornerRow.md), run `lake build Tests.CornerRow` in the repository root. For the [full study](../studies/atlas-cohort/SWITCH56.md), use the following from `studies/atlas-cohort`. These first checks have no long blank replay of the switch. The local comparison assumes its initial data and the overlap calculation assumes an entrance.

```sh
export LEAN_NUM_THREADS=2
lake build Sweep56.Copies SwitchJoin.Overlap SwitchJoin.Counts PilotThirtyTwo.Options
lake env leanchecker --verbose Sweep56.Copies SwitchJoin.Overlap SwitchJoin.Counts PilotThirtyTwo.Options
python3 -B switch56.py --output switch56.html
python3 -B explore_1600.py --output paths368.html
python3 -B scan_interruptions.py
```

Keep that directory and run the full checks separately. The first command joins all three portions to the previously certified opening and final segment. The gain-only and period-172 studies still have explicit remaining obligations.

```sh
python3 -Bu verify_switch56.py --numerical --replay
lake env lean --run SwitchJoinExport.lean
python3 -Bu verify_short1600.py --pilot
python3 -Bu verify_short1600.py --combined
python3 -Bu verify_sample368.py --output paths368.html
python3 -Bu verify_gain_seventy_two.py --forecast
python3 -Bu verify_pilot_thirty_two.py --forecast
python3 -Bu verify_schedule_thirty_two.py
```

### Frontiers over intervals and the 348-path study

The [three-move client](CornerInterval.md) uses just the library and its tests. The [study](../studies/atlas-cohort/SWITCH48.md) also supplies a small check of the difference table that can run without the long trajectory.

```sh
lake build Tests.CornerInterval
lake env leanchecker --fresh --verbose Tests.CornerInterval
cd studies/atlas-cohort
lake build Sweep48.Changes PilotTwentyFour.Profile
lake env leanchecker --verbose Sweep48.Changes PilotTwentyFour.Profile
python3 -B switch48.py --output switch48.html
python3 -B explore_1300.py --output paths348.html
```

For the longer checks, stay in `studies/atlas-cohort`. A checked table becomes a claim about the actual trajectory only after the incoming segments have been proved and joined.

```sh
export LEAN_NUM_THREADS=2
python3 -Bu verify_switch48.py --numerical --replay
python3 -Bu verify_short1300.py --pilot
python3 -Bu verify_short1300.py --combined
python3 -Bu verify_sample348.py --output paths348.html
python3 -Bu verify_gain_sixty_four.py --forecast
python3 -Bu verify_pilot_twenty_four.py --forecast
python3 -Bu verify_schedule_twenty_four.py
```

### The ray test and the 331-path study

Build `Tests.CornerRay` in the library root for a minimal check. In `studies/atlas-cohort` the first four commands below need no long replay. The [full study](../studies/atlas-cohort/SWITCH40.md) begins with the fifth command. The four large targets can be run independently, with the schedule and combined sample reusing older proofs.

```sh
export LEAN_NUM_THREADS=2
lake build Sweep40.Gap5886 Sweep40.Check PilotSixteen.Capacity
python3 -B ray_losses.py --output ray-losses.html
python3 -B forecast_switch.py
python3 -B verify_switch40.py --numerical
python3 -B verify_short_million.py --pilot
python3 -B verify_short_million.py --combined
python3 -B verify_sample331.py --output paths331.html
python3 -B verify_gain_fifty_six.py --forecast
python3 -B verify_pilot_sixteen.py --forecast
python3 -B verify_schedule_sixteen.py
```

The hosted `ray` job runs independently of the long checks. The Short, Switch and Gain chains supply verified exports to the aggregate ledger. Extended bridge probes and blocks run on independent or full manual dispatch. See the [verification review](../studies/atlas-cohort/REVIEW-SWITCH40.md) for scope and resource limits.

### Two successive joint displacements and the 32-site census

The [library results](DoubleLoss.md) are part of the small root build. For a quick study check, use `lake build Sweep32.Twins` from `studies/atlas-cohort`. It proves the six-site counterexample on move 26 and the adjacent southeast pairs on moves 52 and 53 without the long switch replay. `lake build Sweep32.Square` tests a short sequence in the supplied local board. The whole-chain check establishes that the board is reached from blank.

The following commands run in `studies/atlas-cohort`. Each long proof has its own entry point. The combined schedule and the 311-path export also build older studies. Allow substantial disk space and hours for cold builds. Lower the thread count if memory is tight.

```bash
export LEAN_NUM_THREADS=2
python3 -B verify_switch32.py --numerical
python3 -B forecast_switch.py
python3 -B joint_losses.py --output /new/path/joint-losses.html
python3 -B verify_short700.py --pilot
python3 -B verify_short700.py --combined
python3 -B verify_sample311.py --output /new/path/paths311.html
python3 -B verify_gain_forty_eight.py --forecast
python3 -B verify_pilot_eight.py --forecast
python3 -B verify_schedule_eight.py
```

For a second kernel pass on the two switch targets after building them, run `LEAN_NUM_THREADS=1 lake env leanchecker --verbose Switch32 Sweep32`. The `--fresh` flag on the verifier requests the much larger import closure. The C++ forecast now records the previous visit to each displaced site and checks gap parity against the departure count at each joint loss starting at landing four. Counts of events in the forecast are numerical.

### The 27 first losses and 289 blank paths

The [one-step geometry](CornerLoss.md) is part of the root library. In `studies/atlas-cohort`, choose the study you want. These targets can take hours, particularly from a cold build. The [scope note](../studies/atlas-cohort/REVIEW-SWITCH24.md) separates the studies and the remaining entrance obligations.

```bash
export LEAN_NUM_THREADS=2
python3 -B verify_switch24.py --numerical
python3 -B forecast_switch.py
python3 -B corner_losses.py --output /new/path/corner-losses.html
python3 -B verify_short508.py --pilot
python3 -B verify_short508.py --combined
python3 -B verify_sample289.py --output /new/path/paths289.html
python3 -B verify_gain_forty.py --forecast
python3 -B verify_bridge_join.py
python3 -B verify_pilot172.py
python3 -B verify_schedule_pilot.py
```

The optional `forecast_switch.py` scan needs a C++17 compiler. It counts losses at each landing through 62,357,192 for comparison with selected Lean witnesses. Only those witnesses and the 27-site census are certified here. Use the tracker command below to bundle the linked pages and data. Add `--fresh` to the switch check for an additional kernel replay of the full import closure.

To repeat the second pass on just the new switch modules, build the two targets first. In the pinned Lean version, each name passed to `leanchecker` without `--fresh` selects that module and its children. On a clean build the command below covers 507 files under Switch24 and 271 under Sweep27. It replays their declarations against the compiled imports. Keep the thread count low on small machines.

```bash
lake build Switch24 Sweep27
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Switch24 Sweep27
```

For a smaller test, `lake build Sweep27.Group8` checks three local steps, including the 50-cell example. That target alone does not establish the incoming history. The bridge test uses three replays and explicit hypotheses for the earlier prefix and remaining blocks. The last schedule command requires the historical aggregate. The four individual quarter jobs remain available by manual workflow dispatch.

### A complete boundary at 16,777,216 and a return after 50 starts

Use the root [library check](#library-and-consumer) for the [departure-count theorem](ExtremeVisits.md). In `studies/atlas-cohort`, the following commands check the new studies. The sample audit compares every field of the 264 proof-carrying entries with the reader. The switch simulation counts numerical recurrences separately.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_switch16.py --numerical
python3 -B extreme_visits.py --output /new/path/extreme-visits.html
python3 -B verify_short350.py --pilot
python3 -B verify_short350.py --combined
python3 -B verify_gap328.py
python3 -B verify_sample264.py --output /new/path/paths264.html
python3 -B verify_gain_thirty_two.py --forecast
python3 -B verify_bridge172.py
python3 -B verify_bridge_anchor.py
```

The [switch continuation](../studies/atlas-cohort/SWITCH16.md) and [one-tile approach](../studies/atlas-cohort/GAIN-THIRTY-TWO.md) remain partial. The [anchor comparison](../studies/atlas-cohort/BRIDGE-COST.md) also accepts `--historical`, which imports the earlier checkpoint. The [local subdivision benchmark](../studies/atlas-cohort/benchmark_switch16.py) assumes the switch block has already been built. Use the full tracker command below for navigation between pages.

### Control from blank, the conditional switch and snapshot histories

From `studies/atlas-cohort`, start with the small independent proofs. The two conditional checks assume the terminal control checkpoint. The switch entry point below still assumes a middle trajectory.

```sh
python3 -B verify_short19.py --pilot
python3 -B verify_short19.py --combined
python3 -B verify_split168.py --fresh
python3 -B verify_clear100.py --conditional
python3 -B verify_erasure.py --conditional
python3 -B corner_history.py --check
python3 -B verify_switch_guard.py --numerical
python3 -B verify_gain_twenty_four.py
```

The [corner library](Corner.md) and [guarded replay](GuardedReplay.md) have no dependency on the cohort. The [switch study](../studies/atlas-cohort/SWITCH-GUARD.md) checks the proposed projection, counterexamples to weaker tests and the two ends of the path. The [gain-only study](../studies/atlas-cohort/GAIN-TWENTY-FOUR.md) gives the separate command for the 729 finite representatives. The [drift-line proof](../studies/atlas-cohort/LINES.md) uses one of the ten pilots.

To inspect a smaller piece of the [control bridge](../studies/atlas-cohort/MEGA100.md), choose one of these commands. They do not need the preceding 92 million moves. Each batch imports the shared endpoint data, checks the exact interval and guard in the type of each block theorem, audits axioms and replays the block modules against imports.

```sh
python3 -B verify_bridge_blocks.py --plan
python3 -B verify_bridge_blocks.py --pilot
python3 -B verify_bridge_blocks.py --quarter 1
```

The plan checks only the partition and source headers. The pilot selects both ends and both halves at each frame exit. The four quarters numbered 1 through 4 each cover 2,523,136 moves. The first two contain 155 modules each, the last two 154 each. Their union checks all segments from their supplied inputs. For the unconditional result build `Mega100`, `Control100`, `Clear100` and `LastFailure.Vanishing` using the full commands below. Allow substantial time and storage for the earlier proofs. A single hosted job has already exceeded its time limit on the earlier cumulative checks. The independent jobs do not substitute for the join. See the [review](../studies/atlas-cohort/REVIEW102375435.md) for exactly what was replayed.

### Opposite corners and site intervals

Run these from `studies/atlas-cohort`. The first command replays the proofs, exports, altered examples and numerical reconstruction of all 762 surveyed gaps. The site theorem by itself requires only `lake build LastFailure.Intervals`.

```sh
python3 -B verify_opposite.py --fresh --numerical
python3 -B opposite_view.py --output opposite.html --sites site-runs.html
python3 -B verify_short18.py --pilot
python3 -B verify_short18.py --combined
python3 -B explore_opposite.py --output paths218.html
python3 -B verify_gain_sixteen.py
```

See the [evidence and credit](../studies/atlas-cohort/REVIEW92274688.md) for the distinction between the two proofs from blank and the conditional switch. That revision left the control open. The new control bridge is complete. The gain-only prefix is still open.

### Three interruptions and remote marks

From `studies/atlas-cohort`, the [column classification](../studies/atlas-cohort/GAP726.md) checks the blank path, including every translated copy and two duplicate-free counts. The [terminal fragment](../studies/atlas-cohort/RETURN92.md) checks the last 1,387 moves from a supplied state. Reaching that state from blank is still open.

```sh
python3 -B verify_gap726.py --fresh --numerical
python3 -B verify_return92_mask.py --fresh --numerical
python3 -B verify_short16.py --pilot
python3 -B verify_short16.py --combined
python3 -B verify_gain_eight.py
```

See [checks and credit](../studies/atlas-cohort/REVIEW83886080.md) for the independent checker and the two distinct prefix campaigns.

### Two gaps, six marked corners and unequal drift

Start in `studies/atlas-cohort`. The [period-196 classification](../studies/atlas-cohort/MARKED196.md) imports its own blank proof and an earlier blank LLRL proof. The [92-clear result](../studies/atlas-cohort/RETURN92.md) has two entrance premises. Its numerical check does not discharge them.

```sh
python3 -B verify_marked196.py --fresh --numerical
python3 -B verify_return92.py --fresh --numerical
python3 -B verify_short30.py --pilot
python3 -B verify_short30.py --combined
python3 -B verify_gain_four.py
```

For independent comparisons and optional archived-decider checks see the [audit notes](../studies/atlas-cohort/REVIEW75497472.md).

### Nine gaps, 154 paths and the 67,108,864-move control

The first command builds the [complete gap classification](../studies/atlas-cohort/RETURN60.md) separately. It checks the entire import closure in a new kernel environment. The finite cross-check compares 200 independent lag fields. The next commands add the short cohort, the separate rigid word, the joint sample and the gain-only experiment.

```sh
python3 -B verify_return60.py --fresh --numerical
python3 -B verify_short25.py --pilot
python3 -B verify_short25.py --combined
python3 -B verify_return60.py --combined
python3 -B verify_gain_only.py
```

The [terminal comparison](../studies/atlas-cohort/MEGA56.md) uses a supplied late state. The full control needs all prior prefixes. The cumulative ledger also requires every earlier frontier batch. Allow substantial time and disk space for a clean build. Use new output paths. The aggregate is a checked crosswalk of the Lean exports with the survey.

```sh
python3 -B verify_mega48.py
python3 -B benchmark_mega48.py
python3 -B verify_control48.py
python3 -B verify_mega56.py
python3 -B verify_control56.py
python3 -B verify_mega64.py
python3 -B verify_control64.py
python3 -B verify_mega72.py
python3 -B verify_control72.py
python3 -B verify_mega80.py
python3 -B verify_control80.py
python3 -B verify_mega88.py
python3 -B verify_control88.py
python3 -B verify_mega100.py
python3 -B verify_control100.py
python3 -B verify_clear100.py
python3 -B verify_erasure.py
python3 -B progress.py /new/path/progress.csv --tracker /new/path/tracker
python3 -B plan_short.py /new/path/progress.csv
python3 -B plan_next.py /new/path/progress.csv | cmp - next-43.csv
python3 -B plan_after38.py /new/path/progress.csv | cmp - next-30.csv
python3 -B plan_after26.py /new/path/progress.csv | cmp - next-26.csv
python3 -B plan_after25.py /new/path/progress.csv | cmp - next-31.csv
python3 -B plan_after30.py /new/path/progress.csv | cmp - next-17.csv
python3 -B plan_after16.py /new/path/progress.csv | cmp - next-19.csv
python3 -B plan_after18.py /new/path/progress.csv | cmp - next-20.csv
python3 -B plan_after19.py /new/path/progress.csv | cmp - next-27.csv
python3 -B plan_after350.py /new/path/progress.csv | cmp - next-508349.csv
python3 -B plan_after508.py /new/path/progress.csv | cmp - next-700000.csv
python3 -B plan_after700.py /new/path/progress.csv | cmp - next-1000000.csv
python3 -B plan_after_million.py /new/path/progress.csv | cmp - next-1300000.csv
```

Open `Atlas-progress-Switch32.html`, `joint-losses.html` or `paths311.html`. Leave the generated pages and CSV files together. The tracker includes the exact LLRL schedules from [the Lean interval export](../studies/atlas-cohort/GapBandsExport.lean). The explorer includes the two long cases. See [scope and reproduction](../studies/atlas-cohort/REVIEW58720256.md) for the separate Atlas and McNamara comparisons.

## Independent statement comparison

On Linux with a working unprivileged bubblewrap installation, start with a **new clone** and no prior `.lake` directory. Run this before building other targets.

```sh
git clone --depth 1 --branch v0.2.0 https://github.com/lcww1/turmite-lean-interop.git compare-interop
cd compare-interop
lake comparator --config comparator.json --paranoid
```

The [library workflow](../.github/workflows/library.yml) shows the pinned installer and exact command. See `lake help comparator` for the trust assumptions. Review the [statement file](../Challenge.lean) yourself. Its six intentional placeholders specify the obligations. The [solution](../Solution.lean) imports only the proved library. Never import both into one environment because they define the same names. Comparator checks that the solutions prove the specified types under the [allowed axioms](../comparator.json). This cannot verify that the chosen mathematical model matches an intended external convention.

## Original-source build

The self-contained release avoids requiring a particular layout of the upstream research projects. This optional second check instead compiles the comparison proofs against **the original declarations** on Lean 4.36.0.

```sh
python3 scripts/upstream.py
```

The [manifest](../scripts/upstream.csv) records the repository, full revision, path, module path and SHA-256 for 31 TurmiteLean files and Boersma's Steady.lean. The [script](../scripts/upstream.py) checks every file before building. It selects the comparison definitions and proofs directly from this checkout, reuses the original geometric lemmas and speed proof, and builds a separate pre-module project. It audits the six `TurmiteInteropNative` declarations, type-checks a client proof mentioning both original types and replays the adapter. The original files remain unmodified. This compatibility check covers the pinned revisions only.

To retain a usable Lean 4.36 project, choose a **new** directory outside this checkout.

```sh
python3 scripts/upstream.py --out ../interop-native
cd ../interop-native
printf 'import TurmiteInteropNative\n#check TurmiteInteropNative.fixed_period_iff\n' | lake env lean --stdin
```

Use `--sources DIR` to supply an offline tree arranged by the manifest's `module_path` column. The same hashes are required. Elan must already have the 4.36.0 toolchain for an offline run. The native project is a separate workspace. Avoid mixing its original declarations and the scoped release in the same project.

## Palomar packaging

[formalization.yaml](../formalization.yaml) records the mathematical sources, theorem alignment, AI assistance, divergence and review status. It uses the JSON subset of YAML. The [manual workflow](../.github/workflows/palomar-preflight.yml) follows the [pinned PalomarSubmission instructions](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8). It is separate from ordinary CI.

A responsible author or maintainer can select **Palomar advisory preflight** in Actions, choose a ref and confirm the role if it applies. The workflow checks that ref using the full advisory profile. It does not register a result. Before considering any submission, review the target statements, provenance, licenses and current registry policies. Update both pipeline pins together if the workflow is refreshed.
