# TurmiteLean Interop

[![Library](https://github.com/lcww1/turmite-lean-interop/actions/workflows/library.yml/badge.svg?branch=main)](https://github.com/lcww1/turmite-lean-interop/actions/workflows/library.yml)
[![Packet](https://github.com/lcww1/turmite-lean-interop/actions/workflows/packet.yml/badge.svg?branch=main)](https://github.com/lcww1/turmite-lean-interop/actions/workflows/packet.yml)
[![Research](https://github.com/lcww1/turmite-lean-interop/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/lcww1/turmite-lean-interop/actions/workflows/check.yml)
[MIT](LICENSE) · [Cite](#cite-and-contribute) · [What CI checks](docs/Verification.md#continuous-integration)

**When does an ant’s highway begin?** For `LLRLLR` on a blank grid, positions repeat with a shift every 18 moves from move 38. Incoming headings agree from 39. The colours read before writing agree from 55.

- **Check a walk in Python.** [Try the 29 cases](PACKET.md), [compare your reader](PACKET.md#compare-an-independent-reader) or [build the standalone ZIP](docs/Verification.md#build-the-standalone-packet). Run `python3 -B scripts/test_certificate.py` in this checkout or the unpacked draft. Python 3.9+ and its standard library suffice.
- **Start on the standard highway.** [Eleven black cells suffice immediately and thirteen are necessary and sufficient for exact entry at move one](docs/BusyAntMinima.md). Lean checks the minimum and all optimal phases for each clock.
- **Recover a missing prefix.** [The last-departure theorem](docs/LastDeparture.md#recovering-a-missing-observation-prefix) characterizes when future observations determine the entire past of a reversible single-site walker.
- **Import a busy-ant start.** [Replay one or all 112 starts](docs/BusyAnt.md) from Bartosz Naskręcki’s table and check exactly when the position, incoming heading and colour read begin translating together.
- **Reuse a Lean theorem.** [Install v0.2.0](#import-from-another-project), [choose a theorem](https://github.com/lcww1/turmite-lean-interop/blob/b30188f94a4c303542e478921e7437d48e3c6e85/docs/Reuse.md) or try the [running maximum example](https://github.com/lcww1/turmite-lean-interop/blob/b30188f94a4c303542e478921e7437d48e3c6e85/examples/RecordRadius.lean). The library uses Lean 4.37.1 with no external Lake dependencies.
- **Explore the research.** Compare [four onset clocks](https://github.com/lcww1/turmite-lean-interop/tree/b30188f94a4c303542e478921e7437d48e3c6e85/studies/onsets) or follow the [latest studies](#research-on-positional-and-observational-highways) on `main`.

The bridge transfers an eventual translating period and displacement between the position trace and the full observation trace of a valid cyclic L/R ant with finite initial paint. The onset can change. The least positive translating periods agree. See the [six formal statements](#formal-statements) and [model credits](NOTICE.md).

## Import from another project

Use `leanprover/lean4:v4.37.1` in `lean-toolchain`. Add this block to your `lakefile.toml` and run `lake update TurmiteLeanInterop`.

```toml
[[require]]
name = "TurmiteLeanInterop"
git = "https://github.com/lcww1/turmite-lean-interop.git"
rev = "v0.2.0"
```

Save the following as `Check.lean` and run `lake lean Check.lean`. The proof uses your positional theorem `h` as its only dynamical input.

```lean
import TurmiteInterop

open TurmiteInterop

def rl : Word := ⟨[.right, .left], by decide⟩

example {p : Nat} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0))
    (h : ∃ N, Translates rl blank N p v) :
    Observed (machine rl 1) (encode blank 1) p (point v) :=
  (fixed_period_iff rfl (valid_blank rl) paint_blank hp hv).mp h
```

The `1` in `machine rl 1` means the alphabet has **two** phases. In general, supply `n` such that the word length is `n + 1`. To transfer a proof in reverse, use `.mpr`. The [painted client](https://github.com/lcww1/turmite-lean-interop/blob/b30188f94a4c303542e478921e7437d48e3c6e85/examples/Client.lean) shows how to specify a painted start and transfer a least-period proof back.

### Which revision should I use?

Pin the [slim library release](https://github.com/lcww1/turmite-lean-interop/releases/tag/v0.2.0) and commit your Lake manifest. Its [verified source](https://github.com/lcww1/turmite-lean-interop/actions/runs/52757010342) is `b30188f94a4c303542e478921e7437d48e3c6e85`. Use `import TurmiteInterop.ReplayCut` for checkpoint cuts or `import TurmiteInterop.Replay` for the replay utilities.

`main` is a combined research checkout. It includes additional imports, Atlas proofs and the [draft certificate profile](docs/CertificateProfile.md). The separate Atlas proofs project mentioned in the release guide is pending verification and publication. Neither the library nor the packet requires it. For the original Lean 4.36 declarations, see the [original-source build](docs/Verification.md#original-source-build).

## Formal statements

All names below are in `TurmiteInterop`. The [standalone statements](Challenge.lean) and [proof entry point](Solution.lean) expose six targets for independent comparison.

| Theorem | What it preserves or yields |
| --- | --- |
| [`run_eq`](TurmiteInterop/Bridge.lean) | At each physical time, the encoded walk agrees with the machine on position, incoming direction and the **entire** tape. The initial tape may have infinite support. |
| [`run_decode`](TurmiteInterop/Bridge.lean) | Starting with any configuration of the corresponding four-heading machine, decoding after a run agrees with walking from the decoded start. |
| [`fixed_period_iff`](TurmiteInterop/Bridge.lean) | For each positive lag and nonzero vector, eventual positional translation is equivalent to eventual translation of the observed trace with the identical lag and vector. |
| [`least_period_iff`](TurmiteInterop/Bridge.lean) | A specified lag is least among all positive lags admitting some nonzero drift on one side exactly when it is least on the other. |
| [`highway_iff`](TurmiteInterop/Bridge.lean) | A positional highway exists exactly when a machine highway exists. |
| [`sublinear_of_no_highway`](TurmiteInterop/Speed.lean) | With no positional highway, for each natural C, eventually C times either absolute coordinate is at most elapsed time. This transports the McNamara–Boersma result. |

The length must match the encoded alphabet, and word-side runs require in-range phases. The last four statements assume valid phases and finite initial paint. The comparison concerns a cyclic word ant with one head, unit steps and a zero background. It makes no assertion that an arbitrary finite-state machine comes from a word, that the whole trail translates, or that a particular rule reaches a highway.

See the [API and proof guide](docs/Guide.md) for the coordinate convention, precise hypotheses, proof of lag preservation, smaller imports and use with existing machine-side results.

## Verify

To check the released library, start in a new directory with elan and Python 3.10+ available. To check a research revision, run the last two commands from that checkout.

```sh
git clone --depth 1 --branch v0.2.0 https://github.com/lcww1/turmite-lean-interop.git
cd turmite-lean-interop
lake build
python3 scripts/verify.py
```

The build includes [regression proofs](Tests.lean). The Python check adds isolated specification elaboration, axiom checks, kernel replay and a new downstream project. **Only** `Challenge.lean` contains six deliberate `by sorry` placeholders. It is excluded from the default build and the import chain of every proof. Its warnings are expected during the isolated check. Import `TurmiteInterop` for the proved results.

The [verification guide](docs/Verification.md) covers clean Linux Comparator runs, the separate Lean 4.36 build and the optional Palomar preflight. A preflight is advisory. No registry status or independent human review is claimed.

## Cite and contribute

Liam Welsh. *TurmiteLean Interop*, [version 0.2.0](https://github.com/lcww1/turmite-lean-interop/tree/v0.2.0), 2026. [CITATION.cff](CITATION.cff) · [BibTeX](CITATION.bib)

The citation files refer to the release. Include the declaration name and resolved commit from your Lake manifest. For a study, cite the exact research commit and proof or data file. For a [certificate](PACKET.md), include the profile, input SHA-256 and reader version. Please credit the [underlying sources](NOTICE.md) for any results you use. OpenAI Codex developed the comparison and packaging under Welsh's direction.

Before starting a new formalization, check the [API guide](docs/Guide.md) and [open issues](https://github.com/lcww1/turmite-lean-interop/issues). An issue naming your intended theorem, upstream declaration and assumptions helps others avoid duplicating the work. Contributions should include a small client proof, keep the import graph free of placeholders, and run the checks above. For changes to a comparison target, update the isolated statement, metadata and Comparator configuration together.

## Research on positional and observational highways

[**When one wait suffices and two still matter**](studies/atlas-cohort/RESULTS-COVERS.md) · [All 1,662 losses](studies/atlas-cohort/LOSS1662.md) · [Blank pilot](studies/atlas-cohort/LOSS-PILOT.md) · [Eight walks](studies/atlas-cohort/SHORT4000.md) · [Six cells south, five west](studies/atlas-cohort/NEXT-LENGTH.md) · [75,497,472 moves](studies/atlas-cohort/PILOT-SEVENTY-TWO.md)

[**When the last shared witness disappears**](studies/atlas-cohort/RESULTS-LOSS.md) · [Two ways to lose it](studies/atlas-cohort/LOSS260.md) · [Two necessary waits](studies/atlas-cohort/COVERS.md) · [Minimum readings](studies/atlas-cohort/BY-LENGTH.md) · [427 blank paths](studies/atlas-cohort/Sample427.lean) · [67,108,864-move control](studies/atlas-cohort/PILOT-SIXTY-FOUR.md)

[**What can two snapshots prove?**](studies/atlas-cohort/RESULTS-WAITS.md) · [Two-cell example](studies/atlas-cohort/RESIDUE-COST.md) · [Initial waits on 45 walks](studies/atlas-cohort/WAITS.md) · [418 blank paths](studies/atlas-cohort/Sample418.lean) · [58,720,256-move control](studies/atlas-cohort/PILOT-FIFTY-SIX.md)

[**How many highway tests can one cell defeat?**](studies/atlas-cohort/RESULTS-FIVE-TEN.md) One cell explains five simultaneous interruptions on one walk and ten on another. The proofs distinguish an interruption from a wait for the first success.

[**Ten interruptions and the initial waits**](studies/atlas-cohort/RESULTS-TEN.md) · [Proof from blank](studies/atlas-cohort/Ten.lean) · [Counting from snapshots](docs/VisitResidues.md) · [403 paths](studies/atlas-cohort/SAMPLE403.md) · [Independent control](studies/atlas-cohort/PILOT-FORTY-EIGHT.md)

[**Five interruptions, one cell**](studies/atlas-cohort/RESULTS-FIVE.md) · [All-lag proof](studies/atlas-cohort/Five.lean) · [Reusable lemma](docs/Interruptions.md) · [385 paths](studies/atlas-cohort/SHORT2000.md) · [LLRRLLR from blank](studies/atlas-cohort/GAIN-FINISH.md) · [Period-172 prefix](studies/atlas-cohort/PILOT-FORTY.md)

[**One highway switches corners**](studies/atlas-cohort/RESULTS-SWITCH56.md) · [Blank proof](studies/atlas-cohort/SwitchJoin.lean) · [Two-row theorem](docs/CornerRow.md) · [368 paths](studies/atlas-cohort/SHORT1600.md) · [Visit bounds](studies/atlas-cohort/GAIN-SEVENTY-TWO.md) · [Frame costs](studies/atlas-cohort/PILOT-THIRTY-TWO.md)

[**Ten changes between losses**](studies/atlas-cohort/RESULTS-SWITCH48.md) · [Interval theorem](docs/CornerInterval.md) · [Proof through 52,337,059](studies/atlas-cohort/SWITCH48.md) · [348 paths](studies/atlas-cohort/SHORT1300.md) · [133 necessary departures](studies/atlas-cohort/GAIN-SIXTY-FOUR.md) · [Seven crossings](studies/atlas-cohort/PILOT-TWENTY-FOUR.md) · [Review](studies/atlas-cohort/REVIEW-SWITCH48.md)

[**One loss or two?**](studies/atlas-cohort/RESULTS-SWITCH40.md) · [Ray test](docs/CornerRay.md) · [Identical windows](studies/atlas-cohort/RESULTS-SWITCH40.md#what-a-local-observer-misses) · [31 landings](studies/atlas-cohort/SWITCH40.md) · [331 paths](studies/atlas-cohort/SHORT-MILLION.md) · [86 records](studies/atlas-cohort/GAIN-FIFTY-SIX.md) · [Two exits](studies/atlas-cohort/PILOT-SIXTEEN.md)

[**One landing, two losses**](studies/atlas-cohort/RESULTS-SWITCH32.md) · [Gap parity and consecutive losses](docs/DoubleLoss.md) · [32 sites](studies/atlas-cohort/SWITCH32.md) · [311 paths](studies/atlas-cohort/SHORT700.md) · [55 records](studies/atlas-cohort/GAIN-FORTY-EIGHT.md) · [Five exits](studies/atlas-cohort/PILOT-EIGHT.md) · [Review](studies/atlas-cohort/REVIEW-SWITCH32.md)

[**Fifty cells away and two losses at once**](studies/atlas-cohort/RESULTS-SWITCH24.md) · [One-step geometry](docs/CornerLoss.md) · [27 first losses](studies/atlas-cohort/SWITCH24.md) · [289 paths](studies/atlas-cohort/SHORT508.md) · [Two exits](studies/atlas-cohort/GAIN-FORTY.md) · [Bridge trials](studies/atlas-cohort/BRIDGE-TRIAL.md) · [Scope](studies/atlas-cohort/REVIEW-SWITCH24.md)

[**Twice around a square**](studies/atlas-cohort/RESULTS-SWITCH16.md) · [Exact counts](docs/ExtremeVisits.md) · [Seven turns](docs/TurnPrefix.md) · [16,777,216 moves](studies/atlas-cohort/SWITCH16.md) · [A 50-start window](studies/atlas-cohort/GAP328.md) · [264 paths](studies/atlas-cohort/Sample264.lean) · [One tile](studies/atlas-cohort/GAIN-THIRTY-TWO.md) · [Bridge costs](studies/atlas-cohort/BRIDGE-COST.md) · [Audit](studies/atlas-cohort/REVIEW-SWITCH16.md)

[**Two permanent marks and one that disappears**](studies/atlas-cohort/RESULTS-102375435.md) · [Control from blank](studies/atlas-cohort/MEGA100.md) · [Switch](studies/atlas-cohort/SWITCH-GUARD.md) · [Two interruptions](studies/atlas-cohort/LINES.md) · [237 paths](studies/atlas-cohort/SHORT19.md) · [37 readings](studies/atlas-cohort/GAIN-TWENTY-FOUR.md) · [Evidence](studies/atlas-cohort/REVIEW102375435.md)

[**Opposite corners**](studies/atlas-cohort/RESULTS-92274688.md) · [Why sites return](studies/atlas-cohort/OPPOSITE.md) · [Reusable site theorem](studies/atlas-cohort/LastFailure/Intervals.lean) · [218 paths](studies/atlas-cohort/SHORT18.md) · [One-cell test](studies/atlas-cohort/GAIN-SIXTEEN.md) · [Proof and credit](studies/atlas-cohort/REVIEW92274688.md)

[**Three gaps, one recovery phase**](studies/atlas-cohort/RESULTS-83886080.md) · [Exact columns](studies/atlas-cohort/GAP726.md) · [Reusable copy lemma](studies/atlas-cohort/GapTypes/Blocker.lean) · [What readings hide](studies/atlas-cohort/SHORT16.md) · [Remote marks](studies/atlas-cohort/RETURN92.md) · [Evidence and credit](studies/atlas-cohort/REVIEW83886080.md)

[**Two interruptions, one last mark**](studies/atlas-cohort/RESULTS-75497472.md) · [Marked corners](studies/atlas-cohort/MARKED196.md) · [General edge laws](studies/atlas-cohort/GapTypes/Slide.lean) · [Same future readings](studies/atlas-cohort/SHORT30.md) · [Conditional return after 92](studies/atlas-cohort/RETURN92.md) · [Checks and credit](studies/atlas-cohort/REVIEW75497472.md)

[**Nine interruptions on a primitive highway from blank**](studies/atlas-cohort/RESULTS-67108864.md) · [Marked corners](studies/atlas-cohort/RETURN60.md) · [Lean theorem](studies/atlas-cohort/GapReturn60/Corners.lean) · [25 and a rigid case](studies/atlas-cohort/SHORT25.md) · [154 paths](studies/atlas-cohort/Sample154.lean) · [Gain alone](studies/atlas-cohort/GAIN-ONLY.md) · [Verification](studies/atlas-cohort/REVIEW67108864.md)

[**A highway rectangle can fail again**](studies/atlas-cohort/RESULTS-58720256.md) · [First 14](studies/atlas-cohort/Short26/Pilot.lean) · [26 and a rigid case](studies/atlas-cohort/SHORT26.md) · [Two joint wraps](studies/atlas-cohort/WRAP-CASES.md) · [128-case theorem](studies/atlas-cohort/Sample128.lean) · [Exact gap schedule](studies/atlas-cohort/GAP-BLANK.md) · [Checks and credit](studies/atlas-cohort/REVIEW58720256.md)

[**When do two edges move together?**](studies/atlas-cohort/RESULTS-50331648.md) · [Short study](studies/atlas-cohort/SHORT38.md) · [100 primitive paths](studies/atlas-cohort/Short38.lean) · [Every power of LR](studies/atlas-cohort/LR-POWERS.md) · [How late can gaps return?](studies/atlas-cohort/GAP-RETURN.md) · [Scope and reproduction](studies/atlas-cohort/REVIEW50331648.md)

[**Four clocks for a highway**](studies/atlas-cohort/RESULTS-35252.md) · A short account of the 62 blank proofs, the completed prepared frontier and how to verify the pilot.

[**The departure just before a highway begins**](studies/atlas-cohort/SHORT62.md) · [Explore 62 proofs](studies/atlas-cohort/short62.html) · [Lean census](studies/atlas-cohort/Short62.lean) · [Checks and attribution](studies/atlas-cohort/REVIEW35252.md)

For **100 primitive rules from blank**, Lean proves the exact starts for positions, poses, observations and rectangles. In 49 cases all four clocks differ. The cell just left forces 59 rectangle delays. A further 20 need a different conflicting cell. In [three longer examples](studies/atlas-cohort/GAP-TYPES.md), conditional on specified tape data, increasing the lag can bring gaps back after 32 gapless multiples.


[**When does a highway rectangle stop failing?**](studies/atlas-cohort/LAST-FAILURE.md) · [Interactive examples](studies/atlas-cohort/last-failure.html) · [Lean](studies/atlas-cohort/LastFailure.lean) · [Review](studies/atlas-cohort/REVIEW24504.md)

On blank `LLRL`, two intervals of **152 failures** interrupt the successful starts. No lag fills either gap. Lean proves the last failure is 256,853. [Seven gaps on another path](studies/atlas-cohort/LastFailure/Seven.lean) are proved conditional on its entrance. A [general decision procedure](studies/atlas-cohort/LastFailure/Automatic.lean) computes the exact set of starts on a translating observation tail. With a single extra mark, [seeded LLR](studies/atlas-cohort/LastFailure/Many.lean) admits arbitrarily many gaps without changing a single observation.

[**One more R changes the rectangle delay**](studies/atlas-cohort/FINAL-R.md) · [Lean statements](studies/atlas-cohort/FinalR.lean) · [Interactive replay](studies/atlas-cohort/final-r.html) · [Atlas through lag 12,396](studies/atlas-cohort/FRONTIER12396.md) · [Review](studies/atlas-cohort/REVIEW12396.md)

Two primitive rules agree on their first 124 turns. One waits **21 moves** from full observation agreement to a successful rectangle. The other waits **zero**. [Lag reduction](studies/atlas-cohort/Corner/Reduction.lean) rules out an earlier success by taking a multiple. In [LLR](studies/atlas-cohort/FinalR/LLR.lean), rectangles actually stop working at 52 and resume at 56. [Every translating observation tail from blank](studies/atlas-cohort/Corner/Permanent.lean) eventually admits rectangles for all multiples simultaneously.

Of the 4,880 spellings in the [fixed Atlas survey](studies/primitive-highways/survey/), [**3,635 have Lean classifications from blank**](studies/atlas-cohort/PROGRESS.md). The [102,375,435-move control](studies/atlas-cohort/MEGA100.md) is the first completed blank replay among the [886 prepared paths](studies/atlas-cohort/FRONTIER35252.md). A further 885 classifications assume numerically matched entrances and 360 are survey predictions only. Learn how to [count departures exactly at every extreme](docs/ExtremeVisits.md), [recover extreme sites from a single tape](docs/Corner.md) or [transfer a guarded replay to another tape](docs/GuardedReplay.md).

[**One right turn, every length from four**](studies/atlas-cohort/SINGLE-RIGHT.md) · [Lean statements](studies/atlas-cohort/SingleRight.lean) · [Interactive comparison](studies/atlas-cohort/single-right.html) · [Atlas through lag 6,668](studies/atlas-cohort/FRONTIER6668.md) · [Review](studies/atlas-cohort/REVIEW6668.md)

For every **LᵏR with k ≥ 3**, a blank walk first translates at **24k + 6**. Its heading, turns and full observations follow one move later. A full rectangle first works one move after that. The theorem identifies the [phase sequence](studies/atlas-cohort/SingleRight/Trace.lean) in the notation of Gajardo, Lutfalla and Rao, proves the least period 16k + 4, and rules out earlier starts at any other lag. At the first rectangle clock the smallest one-period box is 5 × 4.

[**Four onset times with drift (2, 2)**](studies/atlas-cohort/THIRTEEN.md) · [All lags and rectangle bounds](studies/atlas-cohort/THIRTEEN-ALL.md) · [Atlas through lag 3,884](studies/atlas-cohort/FRONTIER3884.md) · [Review](studies/atlas-cohort/REVIEW3884.md)

On its highway the primitive rule `LLLLLLRRRRLRL` advances two cells east and two north every 180 moves. From blank, that translation first holds for positions at **210**, for poses and relative turns at **211**, and for full observations at **233**. Why does Tim McNamara’s full rectangle criterion first hold at **291**? Two departures force a rectangle to include a corner where the phases still disagree. [Lean rules out every earlier start](studies/atlas-cohort/Thirteen.lean#L13-L26), even if the lag and drift can change. The [same proof of the walk](studies/atlas-cohort/THIRTEEN.md#earlier-board-exit) explains the mirror rule’s exit after 184,305 moves in McNamara’s finite-board scan.

[**A shared rectangle at 259**](studies/atlas-cohort/PAIR259.md) · [Reusable corner obstruction](studies/atlas-cohort/CORNER.md) · [Later shared rectangles](studies/atlas-cohort/PAIR-ALL.md) · [Atlas through lag 3,048](studies/atlas-cohort/FRONTIER3048.md) · [Review](studies/atlas-cohort/REVIEW3048.md)

From blank, `LLLLLLRRRRR` and `LLLLLLRLRLR` have different periods (78 and 82). Their observations repeat up to translation from moves 205 and 209 respectively. **Both first satisfy Tim McNamara’s full rectangle criterion at move 259** on the same 28 cells. [Lean proves](studies/atlas-cohort/PairAll.lean) that neither can start earlier, even with independent choices of lag, drift and rectangle. At 259 the ants occupy the same cell and read different phases. [The exact minimum](studies/atlas-cohort/PAIR-ALL.md) is 4 × 7 at 259 and 4 × 6 at 292. A [general theorem](studies/atlas-cohort/CORNER.md#a-related-theorem-for-turn-sequences) connects repeating turns with translating poses whenever the walk has an eventual nonzero positional translation.

The 14 additions through lag 3,048 include prefixes of 262,144 moves each. See the [4,194,304-move control](studies/atlas-cohort/MEGA4.md) and [incremental rebuild measurements](studies/atlas-cohort/INCREMENTAL.md).

[**Four onset times from blank**](studies/atlas-cohort/TWELVE.md) · [Any lag or drift](studies/atlas-cohort/TWELVE-ALL.md) · [Atlas through lag 2,060](studies/atlas-cohort/FRONTIER2060.md) · [Verification progress](studies/atlas-cohort/PROGRESS.md)

When does a highway begin? For the primitive rule `LLLLLRRLLRLL`, the position repeats up to translation from **162**, the pose and turn sequence from **163**, and the full observations from **187**. The first full rectangle satisfying Tim McNamara’s conditions starts at **223**. [Lean proves all four thresholds](studies/atlas-cohort/TwelveAll.lean#L110) even when the lag and drift are free. The [interactive tracker](studies/atlas-cohort/FRONTIER2060.md#tracker) illustrates the corner responsible for the final delay.

The 19 additions through lag 2,060 include prefixes of 131,072 moves each. See the [2,097,152-move control](studies/atlas-cohort/MEGA2.md), [module-sharing benchmark](studies/atlas-cohort/MODULES.md) and [review](studies/atlas-cohort/REVIEW2060.md).

[**Three onset times from blank**](studies/atlas-cohort/ELEVEN.md) · [**Atlas frontier through lag 1,662**](studies/atlas-cohort/FRONTIER1662.md) · [Cross-rule timings](studies/atlas-cohort/CROSS.md) · [1,048,576 moves](studies/atlas-cohort/MEGA.md) · [Four priorities](studies/atlas-cohort/PROGRESS.md)

[**Earlier 31 through lag 1,296**](studies/atlas-cohort/FRONTIER1296.md) · [Checkpoint spacing](studies/atlas-cohort/SPACING.md) · [524,288-move control](studies/atlas-cohort/OCTA.md) · [Four priorities](studies/atlas-cohort/PROGRESS.md)

[**Earlier 35 through lag 1,124**](studies/atlas-cohort/FRONTIER1124.md) · [Frequent sources](studies/atlas-cohort/FREQUENT.md) · [262,144-move control](studies/atlas-cohort/QUAD.md)

[**Earlier 45 through lag 876**](studies/atlas-cohort/FRONTIER876.md) · [Reuse inside intervals](docs/IntervalReplay.md) · [Earlier control and timings](studies/atlas-cohort/INTERVALS.md)

[**The 55 additions through lag 726**](studies/atlas-cohort/FRONTIER726.md) · [Local proofs](docs/LocalReplay.md) · [Transfers between spellings](studies/atlas-cohort/LOCAL.md)

[**The 77 additions through lag 576**](studies/atlas-cohort/FRONTIER576.md) · [Checkpoint planner](docs/CheckpointReplay.md) · [Tile sharing](studies/atlas-cohort/REUSE.md)

[**The 106 additions through lag 420**](studies/atlas-cohort/FRONTIER420.md) · [Patch replay API](docs/PatchReplay.md) · [Measurements](studies/atlas-cohort/PATCH.md)

[**The 135 cases through lag 320**](studies/atlas-cohort/FRONTIER320.md) · [Moving-window API](docs/MovingReplay.md) · [Moving replay measurements](studies/atlas-cohort/MOVING.md)

[**The earlier 171 flexible cases through lag 256**](studies/atlas-cohort/FRONTIER256.md) · [Dense versus sparse replay](studies/atlas-cohort/SPARSE.md) · [Tiled checkpoints](docs/SparseReplay.md)

[**Segmented replay and 126 short frontier cases**](studies/atlas-cohort/SHORT.md) · [Dense verifier](docs/SegmentedReplay.md)

Lean verifies complete blank walks to the entrances for `LR` and `LLLLLLRRLRL`, bringing the unconditional count at that stage to **3,174**. Dense, sparse and moving replay certify the same two paths.

[**The 19 rigid frontier cases**](studies/atlas-cohort/FRONTIER.md) · [Least-period test](docs/LeastTranslation.md) · [Lean census](studies/atlas-cohort/Frontier.lean)

Lean classifies 19 rigid prepared paths and a flexible control. Each blank-start theorem requires its own entrance. Independent numerical replays check those entrances. The unconditional blank-start census below retains its original totals.

[**A Lean census of 3,171 Atlas spellings**](studies/atlas-cohort/) · [Visit-count theorem](docs/VisitCount.md) · [Aggregate proofs](studies/atlas-cohort/Cohort/Totals.lean) · [Progress](studies/atlas-cohort/PROGRESS.md)

The census proves flexibility from blank for 3,148 primitive spellings and 23 proper powers, with 99 distinct trace keys. A separate [rigid example](studies/atlas-cohort/Cohort/Control.lean) has the same minimum visit count as a flexible example. The new API and optional study use this checkout.

[**Which positional highways determine their observations?**](studies/primitive-highways/Note.md) · [LLR proofs](studies/primitive-highways/) · [General theorem](TurmiteInterop/Classification.lean) · [Reuse guide](docs/Classification.md)

For any realized translating path of a cyclic word ant, either all compatible tapes share the least observed lag, or the same path admits every positive multiple of its positional lag and even a tape with no observational highway. The primitive rule `LLR` illustrates the second case. Larger least lags and loss of periodicity require infinite paint. The [Atlas study](studies/primitive-highways/survey/) finds flexibility for 1,760 of 1,793 trace keys cited by primitive spellings in this collection. Browse [all 4,880 results](studies/primitive-highways/survey/results.csv) and the [review and attribution record](studies/primitive-highways/REVIEW.md).

[**One ant path, every multiple of 18**](studies/diagonal-highways/) · [Read the PDF](studies/diagonal-highways/Highways.pdf) · [Review the Lean proofs](studies/diagonal-highways/proofs/PowerTransfer/Coding.lean)

For `LLRLLR`, one marked square can delay repetition of the observed colours arbitrarily while the path stays fixed. With infinitely many marks on one diagonal, the same path can have any positive multiple of 18 as its least observed lag, or no observed highway at all. The [study](studies/diagonal-highways/) pins the original v0.1.0 library and shows exactly where finite initial paint matters.
