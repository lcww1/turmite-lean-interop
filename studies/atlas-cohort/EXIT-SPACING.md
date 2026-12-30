# Checkpoint spacing across a real frame exit

[Opening proof](ExitSpacing.lean) · [Benchmark](benchmark_exit_spacing.py) · [Proof checks](verify_exit_spacing.py) · [Raw trials](exit-spacing.csv) · [Earlier single block](LONG-SPACING.md) · [Priorities](PROGRESS.md)

**Try 1,024 moves per checkpoint on one new production batch and keep a 512-move fallback.** On nine consecutive blocks the longer spacing saved **50.86%** of generated Lean source and **23.80%** of compiled bytes. Compiler CPU time fell in every pair, with a median reduction of 10.75%. The longer spacing finished sooner in two rounds and later in two. Its median paired change in elapsed time was +0.63%. The strongest reason to switch is storage.

Retain every expansion boundary and compare every retained state. Measure the new shared declarations as well as the blocks before adopting a library-wide default. Include a different expansion direction. Keep earlier verified releases unchanged.

## What changes at the exit?

The [Mega24 control](MEGA24.md) for `LLRRRRLRRLRLRLRR` first leaves its 368 × 368 frame at move **24,534,847**. The ant has landed at (168, 99) facing east. Every earlier departure fits in the old frame. The next write needs a new east column of 16 × 16 tiles. Changing the width from 23 to 24 tiles changes the keys of tiles above the bottom row. [Padding](Continue/Bridge.lean) compares the heading, cell and all target tiles, including the added zeros. The two encodings at the exit must decode to the same infinite state.

Lean proves that [reusing the old keys fails](ExitSpacing.lean#L55-L64). For example, tile (5, 1) moves from key 28 to key 29. Cell (−113, −153) reads 0 in both correct encodings. Reading the old keys with the new width gives 1.

Both variants prove the same 131,072 moves, from (−58, −114) facing south at move 24,477,696 to (118, 168) facing south at 24,608,768. Seven 16,384-move blocks stay intact. The other block splits into [7,999 moves before the transfer](Mega24/Block24534847.lean) and [8,385 after it](Mega24/Block24543232.lean). Each spacing resumes on its own global multiples after the split.

| Spacing | Full intervals | Split lengths | Direct checks | Interior snapshots | Local tile names |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 255 | 319 + 193 | 257 | 248 | 214 |
| 1,024 | 127 | 831 + 193 | 129 | 120 | 116 |

The nine generated block modules import only [Mega24.Shared](Mega24/Shared.lean). They retain the original rule, frames and boundary states. The generator prunes unused local tile names and inlines single uses for both spacings. Each direct proof uses `MovingReplay.certify (by decide +kernel)`. The blocks mark their snapshots locally irreducible after these checks and combine the proofs with a balanced tree of `Segment.append`.

A tenth module, `ExitJoin`, checks the actual transfer by kernel reduction. Its theorem joins the first four measured blocks, transports the result with `Continue.Padding.lift_segment` and appends the remaining five.

```lean
theorem complete (opening : Segment grid5 (ant band) initial at24477696 24477696) :
    Segment grid (ant band) initial at24608768 24608768
```

[ExitSpacing.opening](ExitSpacing.lean) joins 76 earlier blocks to the previous transfer at 23,236,170. It stops exactly at the start of the experiment. The separate `ExitBridge` imports the original study and the generated modules. Lean checks every retained interior snapshot against the original by `rfl`, including the entire board. The ten boundary times reuse the original constants directly, including both representations at the exit. The bridge applies [ExitSpacing.first_exit](ExitSpacing.lean#L43-L51) to the first four candidate blocks to prove the exact first exit again. Applying `ExitTrial.complete` to the opening proof establishes the full prefix from blank for each spacing. This experiment changes the certificate layout without extending the known walk.

The timed modules use no original proofs of the measured moves. All direct checks, joins, comparisons and bridge results were replayed by Lean's kernel against their imports. Lean reported no axioms for the transfer check, the rejection of the old keys or the cell witness. Both first-exit and prefix proofs used only `propext`, `Classical.choice` and `Quot.sound`.

## Measurements

Sizes include all ten generated modules. They were constant across the four trials at each spacing.

| Spacing | Lean source bytes | Compiled bytes |
| ---: | ---: | ---: |
| 512 | 4,174,140 | 26,572,120 |
| 1,024 | 2,051,027 | 20,247,760 |

Each time is the median in seconds. The last column compares 1,024 with 512 within each round, then gives the median and range of the four percentage changes. A ratio of the two time medians can have a different sign.

| Measurement | 512 | 1,024 | Paired change (range) |
| --- | ---: | ---: | ---: |
| Compile blocks | 26.782 | 25.116 | −4.44% (−8.14% to +19.21%) |
| Compile transfer and join | 0.901 | 0.956 | +8.58% (+2.51% to +162.00%) |
| Replay blocks | 44.667 | 43.105 | +1.77% (−7.71% to +2.89%) |
| Replay transfer and join | 2.640 | 2.725 | −0.34% (−26.40% to +66.72%) |
| Total wall time | 75.274 | 71.737 | +0.63% (−7.46% to +8.64%) |
| Compile blocks, CPU | 135.401 | 119.725 | −10.75% (−12.64% to −8.44%) |
| Replay blocks, CPU | 135.971 | 133.635 | −1.66% (−4.95% to +1.17%) |

Peak RSS in MiB is shown as median / largest observation.

| Measurement | 512 | 1,024 |
| --- | ---: | ---: |
| Largest of nine compiler processes | 624.5 / 647.5 | 614.4 / 639.5 |
| Sum of nine compiler peaks | 5,447.2 / 5,532.9 | 5,364.6 / 5,477.5 |
| One nine-thread checker process | 4,144.6 / 4,642.1 | 3,728.8 / 4,436.0 |
| Compile transfer and join | 519.5 / 519.7 | 519.4 / 521.0 |
| Replay transfer and join | 427.4 / 427.7 | 427.4 / 427.7 |

The sampled one-minute load average ranged from 24.46 to 37.52, with median 28.93. The host was running other jobs. The transfer module has identical source in both variants, yet even its compilation time varied considerably. Four pairs on a shared host cannot establish a general speed advantage.

The nine-thread replay at 1,024 used less peak RSS in all four pairs. The [previous isolated block](LONG-SPACING.md) used **more** replay memory at 1,024. The block and frame differ between experiments, and peak memory depends on how the workers overlap. Multiplying the earlier single-block difference by nine would give a misleading estimate. During the separate verification pass, one four-thread replay of the nine blocks reached 2,385.3 MiB at 512 and 2,425.9 MiB at 1,024. Those two readings are single observations outside the timing series. On a host with limited memory, try fewer replay threads first and measure again.

## Method and limits

The shared Apple M5 Pro had 18 CPU cores and 48 GiB of memory. We used Python 3.13.12 and Lean 4.37.1. Two excluded warm-ups at 1,024 and 512 preceded four paired rounds. Each spacing came first twice, in the order 512, 1,024, 1,024, 512. Each trial used a fresh directory and fresh processes.

1. Compile the nine block modules concurrently, each with `LEAN_NUM_THREADS=2`.
2. Compile `ExitJoin` separately with the same thread setting.
3. Run one `leanchecker --verbose` on all nine block modules with `LEAN_NUM_THREADS=9`.
4. Replay `ExitJoin` separately with one thread.

Wall time includes process startup and imports. CPU time sums user and system time for the indicated block workers. The driver obtains each child's own peak RSS using `wait4`. The sum of the nine compiler peaks is a conservative upper bound on their simultaneous RSS. Peaks can occur at different times and shared pages can be counted repeatedly. The checker peak is measured directly for the single process running the group. These readings exclude other jobs on the host.

The sizes count the nine generated proofs and the transfer module. They exclude shared declarations, prior proofs and the independent bridge. A new production generator could change which tiles are shared across blocks. Extrapolating these percentages to a whole repository, different expansion directions or later frames would need additional tests.

## Reproduction

From `studies/atlas-cohort`, audit the saved CSV against both regenerated source families and print the paired summaries.

```sh
python3 -B benchmark_exit_spacing.py
```

To inspect the two sets of eleven Lean sources without compiling, run `python3 -B verify_exit_spacing.py --emit exit-proof-sources`. The directory must be new. Use the `512` and `1024` subdirectories separately because their modules have the same names. The timed source digest covers the nine block files in chronological order followed by `ExitJoin.lean`. The untimed `ExitBridge.lean` adds the comparisons and proof from blank.

With the pinned toolchain, build the opening proof and compare all retained states. The verifier compiles both generated families, checks the axiom reports and runs `leanchecker` on the opening and every generated module. It requires the full Mega24 proof dependencies. Lower `--workers` if memory is limited.

```sh
python3 -B verify_exit_spacing.py --workers 4
```

To rerun the timings on macOS or Linux, use a fresh output path. The benchmark only builds the shared data dependencies. Each generated proof is checked during compilation and replayed separately against its imports.

```sh
out=$(mktemp -d ./timings.XXXXXX)
python3 -B benchmark_exit_spacing.py --run > "$out/exit-spacing.csv"
python3 -B benchmark_exit_spacing.py --csv "$out/exit-spacing.csv"
```
