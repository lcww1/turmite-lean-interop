# What was checked, and what remains open

[Short account](RESULTS-SWITCH16.md) · [Earlier review](REVIEW102375435.md) · [Reproduction](../../docs/Verification.md)

## Credit and scope

The [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6) supplies the trajectory proposals, their source credits and the rule-level distinctions. The work here concerns proofs for the specified literal blank starts. A known drawing or turn cycle alone does not determine those starts. The [earlier review](REVIEW92274688.md) discusses the Langton’s Ant Project and Tim McNamara’s records separately.

The rectangle criterion is Tim McNamara’s [translated-cycler test](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py). The chronological visit argument draws on Atharva Jillhewar and McNamara’s multicolour treatment. See [NOTICE](../../NOTICE.md) for the sources. This report makes no priority claim about the trajectories, their geometry, or a general method of finding highways. Its contributions can be located in the Lean statements and the explicit computations below.

## The primary example

* [FirstChange](../../TurmiteInterop/ExtremeVisits.lean) uses the first different letter of a mixed word. It improves the earlier recovery of extreme **sites** to recovery of their exact **counts**. The [sharp example](../../TurmiteInterop/FirstSquare.lean), [parity and lifetime corollaries](../../TurmiteInterop/CornerLifetime.lean) and [certificate checker](../../TurmiteInterop/CornerCertificate.lean) are library code. They do not import an Atlas study.
* The root library and a downstream client passed `scripts/verify.py --fresh`. The isolated challenge statements intentionally contain placeholders. The proofs under test do not import them. Separate mathematical reviews by Claude Code and Gemini Antigravity highlighted the first three moves, the distinction between ties and strict dominance, and a parity corollary. These were checks on the argument. The Lean kernel checks the submitted proofs.
* The [turn-prefix test](../../docs/TurnPrefix.md) uses the same chronological ranks to compare different word lengths. The [opening](Sweep22/Opening.lean) rules out a universal interpretation of the 21 late losses. The seven-letter condition is exact for the whole 26-move path, not a necessary condition for every possible loss from a distance.
* The [switch assembler](Switch16.lean) consumes the earlier verified 8,388,608 moves, eight new stages, and an extra continuation. The new 561 generated modules include 512 complete blocks to the target and 31 blocks to the loss of (376, 341). The last of these is partial. They contain 9,583 checked intervals after subdivision. [A second simulation](verify_switch16.py) uses ordinary integer counts, with no checkpoint inputs. It checks both 30-step windows, all four extreme lists, all 22 loss times and the subsequent visits to the exception. Only the displayed 30-step windows enter the comparison theorem.
* `Switch16.four` reaches 17,276,236 for the visit test. For chaining the large sparse snapshots, `Switch16.join_tail` uses the checkpoint at 17,276,019. The final 217 moves of the local test overlap the remaining distance to the proposed cut. They are not counted twice.
* The [verification script](verify_switch16.py) audits 98 declarations including all stage joins and the 21 additional landing checks. [Sweep22](Sweep22.lean) adds twelve modules and uses the existing checkpoints. The separate replay used batches of new modules against compiled imports. No claim is made of a fresh replay of every historical dependency. One combined frontier replay stopped before completion. With the four directional checks separated, each passed.
* The [numerical recurrence count](SWITCH16.md) matches all 27 incoming headings determining the 28-position path, together with a specified 14-symbol and heading string at fixed offsets. It neither tests nor asserts uniqueness up to rotations or reflections. A path may have further isolated matching readings outside the common interval.

## Where a midpoint helps

The block ending at 10,223,616 had the longest Lake build time among 448 new blocks timed together on the M5 Pro, 67 seconds. The [local comparison](benchmark_switch16.py) reran all sixteen original reductions separately on the M2. The median was 1.46 user CPU seconds, while the last interval alone took 100.40. We repeated the slowest interval, 10,222,592 to 10,223,616, under three subdivisions in rotating order. Every trial produced a Lean proof of the same segment from the same imported inputs.

| Check lengths | Three trials, user CPU seconds | Median |
| --- | --- | ---: |
| 1,024 | 101.320, 100.032, 93.401 | 100.032 |
| 512 + 512 | 2.624, 2.741, 2.204 | 2.624 |
| Four times 256 | 2.704, 2.594, 2.402 | 2.594 |

The [generator](generate_switch16.py) adds just one local snapshot at 10,223,104. It costs two fewer intermediate snapshots than four-way division and gives a similar median here. This is a deliberately selected outlier with other work running on both machines. It cannot establish a general speedup or an optimal spacing. The retained change affects one generated source file.

## Other evidence

[Short350](SHORT350.md) separates the prefix-selected sample from the targeted examples. [Sample264](Sample264.lean) adds the period-328 case separately. Its [export audit](verify_sample264.py) checks every displayed field on all 264 paths. A separate browser test replayed all 264 paths, checked their initial rectangle bounds and tested 925 starts including both sides of the interruptions. The short and targeted paths are a selected sample. The literal-word ledger does not estimate frequencies in the population of all ants.

For the [one-tile test](GAIN-THIRTY-TWO.md), the lower bound applies to individual bit observations on arbitrary valid guarded tapes. It is not a lower bound on the effort needed to establish a blank trajectory. For the [bridge checks](BRIDGE-COST.md), a new seeded highway is a different claim from a new unconditional blank classification. The four hosted partitions test parts of the earlier bridge. The original aggregate and its blank ancestry are separate obligations.
