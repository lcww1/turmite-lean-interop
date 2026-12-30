# How far apart should the checkpoints be on the long walk?

[Proof from blank](LongSpacing.lean) · [Measured block](Mega16/Block16777216.lean) · [Driver](benchmark_long_spacing.py) · [Proof checks](verify_long_spacing.py) · [First session](long-spacing.csv) · [Reversed session](long-spacing-reverse.csv) · [Previous test](SPACING.md) · [Progress](PROGRESS.md)

**Pilot 1,024 moves per interval on the next group of long blocks.** On this block it cut the Lean source by 49.75% and the compiled file by 28.14% compared with 512. Median peak compiler memory stayed within 1 MiB. The cost was about 99 MiB more per kernel replay process. Keep 512 for memory-constrained replay workers. Test a block with a frame exit before changing the full generator.

## The common proof obligation

The rule is `LLRRRRLRRLRLRLRR`. We keep the last 16,384 moves of the [16,777,216-move certificate](MEGA16.md) fixed. The frame is 336 × 320 with southwest corner (−184, −152) and four bits per cell. The walker starts this block at (−86, −118) facing south and finishes at (−64, −98) facing north. There is no frame change inside the block.

All three generated Lean modules import [the same data](Mega16/Shared.lean) for the frame, rule and two boundary snapshots. Each proves exactly

```lean
theorem replay : Segment grid (ant band) at16760832 at16777216 16384
```

Each direct interval uses `MovingReplay.certify (by decide +kernel)`. This checks a complete destination and bounds all departures. The generator keeps all the original checkpoints, every second one or every fourth one. It drops unused local tile names and writes single-use local values inline. Values shared with other blocks remain imported. It marks the checkpoint definitions `[local irreducible]` only after the direct checks, then joins the proofs with a balanced tree of `Segment.append`. All spacings use this setting. The comparison cannot isolate the effect of local irreducibility.

| Moves per interval | Direct checks | Internal snapshots | Local names for repeated tile values |
| ---: | ---: | ---: | ---: |
| 512 | 32 | 31 | 44 |
| 1,024 | 16 | 15 | 26 |
| 2,048 | 8 | 7 | 12 |

[LongSpacing.opening](LongSpacing.lean) starts with the last frame transfer at move 16,306,905 and joins the next 28 original block proofs. It stops at 16,760,832 without invoking the proof of the final block. `LongSpacing.complete` takes any proof of the common obligation above and supplies the full 16,777,216-move result from blank.

A separate check recompiles each exact timed source and imports it alongside the earlier proof. Lean proves by `rfl` that every internal snapshot equals its original, including the tape. Both boundary snapshots are already the original constants. Each application of `LongSpacing.complete Control.replay` passed kernel replay. The dependency reports for each generated segment and the resulting full prefix used only `propext`, `Classical.choice` and `Quot.sound`. Those checks ran outside the timings. The benchmark adds no moves to the certificate.

## Results

Each row gives one module's source and compiled bytes and the medians over twelve trials in two sessions. RSS is peak resident memory for a single process, in MiB.

| Spacing | Source bytes | Compiled bytes | Compile s | Replay s | Compile MiB | Replay MiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 419,664 | 2,630,496 | 15.2580 | 14.5965 | 615.5 | 405.9 |
| 1,024 | 210,880 | 1,890,272 | 13.5830 | 13.9985 | 616.0 | 505.1 |
| 2,048 | 102,250 | 1,448,344 | 13.4285 | 14.4010 | 682.4 | 567.9 |

For comparison across workloads, scale sizes and times by 1,000,000 / 16,384. The last two columns give the **largest observed** per-process peaks. Serial jobs can release their memory between blocks. Multiplying those peaks by the number of blocks would misstate the memory required per worker.

| Spacing | Source MiB per million | Compiled MiB per million | Compile s per million | Replay s per million | Max compile MiB | Max replay MiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 24.43 | 153.12 | 931.3 | 890.9 | 629.2 | 406.2 |
| 1,024 | 12.27 | 110.03 | 829.0 | 854.4 | 617.7 | 505.4 |
| 2,048 | 5.95 | 84.30 | 819.6 | 879.0 | 693.9 | 568.2 |

For each round we divided a trial's result by its 512-move counterpart and subtracted one. These percentage changes summarise paired observations. Ratios of the marginal medians can differ.

| Spacing | Median compile change (range) | Median replay change (range) | Median peak compile change | Median peak replay change |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | −10.73% (−19.09% to +11.00%) | −3.57% (−12.32% to +20.29%) | +0.05% | +24.44% |
| 2,048 | −13.23% (−28.91% to −3.08%) | −0.03% (−14.98% to +9.54%) | +10.94% | +39.87% |

The median paired timing changes within each session show how stable the comparison was.

| Spacing | Compile, first | Replay, first | Compile, reversed | Replay, reversed |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | −8.95% | −0.90% | −14.13% | −4.40% |
| 2,048 | −11.40% | +2.74% | −13.23% | −1.99% |

Summing compilation and separate replay within each trial, both longer spacings beat 512 in 11 of 12 rounds. Their median paired savings happened to round to the same 7.57%. Replay alone was faster in 8 of 12 rounds at 1,024 and 6 of 12 at 2,048.

If storage dominates, 2,048 saved 75.64% of the source and 44.94% of the compiled bytes against 512. This spacing used the most memory for both tasks. Its paired median replay time changed direction between sessions.

## Design and limits

Each session uses all six permutations of the three spacings, one per round. Each spacing occurs twice in each position. Each ordered pair of distinct spacings occurs twice in adjacent positions within rounds. Two warm-ups excluded from the results at 2,048 and 512 preceded the 18 timed pairs of processes in each session. The second session reversed the order of all 18 timed trials. We added it when the host load rose sharply during the first session. All 36 timed compilations and separate replays passed.

Each trial used a fresh directory, a fresh Lean compiler and a fresh `leanchecker` process to replay `Control`. Compilation includes kernel checking. Both measurements include process startup and imports. The driver's source generation and the building of imported modules are excluded. The [timing helper](benchmark_sparse.py) collects each child's own peak RSS with `wait4`.

The shared Apple M5 Pro had 18 CPU cores and 48 GiB of memory. The driver used Python 3.13.12, Lean 4.37.1 and two Lean threads. The sampled one-minute load average ranged from 6.183 to 30.932 (median 27.014) in the first session and from 17.266 to 30.704 (median 27.781) in the second. Other jobs ran concurrently. The percentages describe these trials without a claim of statistical significance.

The sizes count only the generated `Control.lean` and its `.olean`. Shared module sizes, frame transfers, the outer prefix proof and changes in tile sharing across blocks are excluded. The rates describe repeating this block's workload. They do not predict total cost at a later entrance. The [earlier benchmark](SPACING.md) used a much smaller board and self-contained checkpoint literals, so the two sets of byte counts have different scopes.

## Reproduction

From `studies/atlas-cohort`, audit the scheduled trials, input and generated source hashes, recorded metadata and summaries with

```sh
python3 -B benchmark_long_spacing.py
```

The saved results produced byte-identical reports on the M5 Pro and M2. Only the M5 Pro supplied the timings.

With the pinned Lean toolchain, build the prefix lemma and replay the three compiled sources and their applications. This needs the earlier Mega16 proof dependencies.

```sh
python3 -B verify_long_spacing.py
lake env leanchecker --verbose LongSpacing
```

To measure two fresh sessions on macOS or Linux using Python 3.10 or later, choose two new output paths. The timed run itself needs only `Mega16.Shared` and its dependencies.

```sh
python3 -B benchmark_long_spacing.py --run > /new/path/times.csv
python3 -B benchmark_long_spacing.py --input /new/path/times.csv
python3 -B benchmark_long_spacing.py --run --reverse > /new/path/repeat.csv
python3 -B benchmark_long_spacing.py --input /new/path/repeat.csv --reverse
```
