# Review of the frontier through lag 320 and moving replay

29 December 2026 · [Classification report](FRONTIER320.md) · [Benchmarks](MOVING.md) · [Progress](PROGRESS.md)

## Independent calculations

A separate Codex agent reconstructed the new roster by subtracting previously covered spellings from the pinned Atlas inventory. It checked the original Git objects and file digests and replayed all 675 checkpoint intervals on the supplied panels. This covered 38,506 departures, flag closure, signed drift, least movement lag, primitivity and the compatible phase offset. Grouping by determinant and residue and counting translated visit levels directly gave the same visit minima. All nine survey fields and the 135 clocks agreed. The calculation began on prepared panels and did not establish reachability from blank.

Different agents developed the moving checker and the study examples. The main verification separately compared 135 numerical blank walks against the ordered Lean exports, checked the 135 dense-to-moving transfers and compared the tile counts with departure coordinates. One changed required phase per numerical entrance was rejected. The two shortest walks were repeated locally. [The study](FRONTIER320.md#how-far-the-proofs-reach-from-blank) distinguishes these checks from formal evidence.

## Claude Code review

Two read-only reviews used Claude Code CLI with model identifier `claude-opus-5-5`, tools disabled and selected source and benchmark material supplied as text. Neither invocation ran code or searched for sources. This was automated criticism, separate from kernel replay and external peer review.

The first pass examined `MovingReplay`, the sparse checker, the extended prefix type, the initial census and the planned benchmark. It found the statement of `run_eq` sound by inspection, including failures, stale data and noncanonical trees. It asked how the longer checkpoints were tied to the original roster, how the 432 prefixes related to 452 records, and how the 48 × 48 conversion was checked.

The second pass reviewed the schedule, the logical tile counts, the conversion and the control timings. It confirmed the arithmetic and highlighted the effects of tile alignment and the concentration of one-tile segments. The full-batch timings were still running and were outside that review.

| Review point | Resolution |
| --- | --- |
| A list replacement could silently leave the old checkpoint in place. | [`exact_schedule`](Frontier320/Schedule.lean) checks record identity, `horizons` confirms one 4,096-step checkpoint and `exact_seeds` ties the 135 extensions to the intended seeds. The [verifier](verify_320.py) also checks the individual exported clocks and lengths by literal rule. |
| A longer segment needs the precise tape, frame and position. | All 135 lifted starts agree structurally with a separate encoding on [−24,24)². The longer example reuses the [−8,24)² frame. The [conversion lemma](../../TurmiteInterop/ReplayTile.lean) transfers the full mathematical state and earlier departure bound. Exact checkpoint equality is stronger than equality after decoding. |
| The 20 earlier cases, and the five longer rigid cases, could be overlooked. | [Coverage](FRONTIER320.md#selection-and-coverage) distinguishes the original 20 without prefixes from the accumulated cohort. Lean checks distinctness and counts, and Python checks completeness against pinned files. |
| Failure of a count could otherwise be recorded as zero. | [`measured_eq`](Frontier320/Profile.lean) uses each successful segment check before removing the optional result. `profile` ties every count to actual departures on the corresponding blank trajectory. |
| A cold start and a change of tile are different events. | The 135 cold starts add to 85 changes between consecutive departures. The [counter](../../TurmiteInterop/MovingProfile.lean) is about logical tile runs on the specified grid. Timing and memory are measured separately. |
| The 135 segments mostly stay on one tile. | Added an [isolated comparison](benchmark_320.py) using only the seven walks with changes. Sparse and moving cases have identical literals. Dense replay changes the representation as well. |
| Imports, checks and trust assumptions need to be visible. | The fresh target imports the schedule, both preceding batches and the new roster through `Checked`, `Resume` and `Windows`. The control study has its own fresh target. The source checks include earlier frontier, library and moving modules through their existing verifiers. Both dense and sparse resume wrappers build against [the same theorem](Frontier/Resume.lean). |

The reviews suggested isolating startup overhead. The measurements include a trivial control in every trial, with methods run in three rotated orders. Some short measurements fall below their baseline. The report therefore gives raw medians and ranges and avoids drawing conclusions from small timing differences.
