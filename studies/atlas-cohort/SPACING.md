# How often should a direct proof save the board?

[Long control](OCTA.md) · [Earlier proof](QUAD.md) · [Driver](benchmark_spacing.py) · [36 measurements](spacing-benchmark.csv) · [Progress](PROGRESS.md)

**On this segment, 256 moves gave the lowest median compile time and peak compile memory. Try 512 to reduce storage.** Moving to 512 cut compiled bytes by 34.93%, with a 1.04% median increase in compile time and 5.49% in separate replay. The compile difference is smaller than the median gap between identical controls.

A spacing of 1,024 is useful when space matters more than time. It cut compiled size by 57.22%, with 9.21% longer compilation and 12.74% longer replay. The [31 new prefixes](Frontier1296/Schedule.lean) and the [extended control](OCTA.md) are separate proofs. This experiment alone does not predict their exact costs.

## One walk, five checkpoint spacings

For `LLRRRRLRRLRLRLRR`, the timed interval runs from move 245,760 to move 262,144. These 16,384 moves correspond to the [penultimate](Quad/Block253952.lean) and [final](Quad/Block262144.lean) blocks of the earlier control. Each module proves the same `SparseReplay.Segment` in the same 80 × 96 frame, with the same spelling, complete initial state and complete final state. The already verified walk to the initial state is excluded. The benchmark adds no moves to the schedule.

Every timed module imports only [MovingReplay](../../TurmiteInterop/MovingReplay.lean). It contains all its own checkpoints and factors repeated tile literals within that module. A direct proof checks each interval with `MovingReplay.certify (by decide +kernel)`. A balanced tree of `Segment.append` proofs joins the intervals. Longer spacings supply fewer boards and require longer individual kernel computations. Each individual interval starts with a cold tile cache.

A reconstruction from blank rotates a direction vector and counts visits before reducing to phases. It compares all 65 shared 256-move boundaries with the [stored control](Quad/Shared.lean) and expands every timed checkpoint to verify the emitted state. A separate check using a modular tape and four compass headings reproduced the 129 states at 128-move spacing. The proof of each interval independently checks the transition between its boards.

The reconstructed states each contain 27 nonzero tiles. At spacing 256, the 65 stored states therefore contain 1,755 occupied tile slots. Only 257 distinct nonzero tile values need literals. At spacing 1,024 the 17 states contain 459 occupied slots and 142 distinct values. Sharing within each module helps explain why reducing the interval count fourfold does not reduce the file size fourfold.

## Measurements

The table shows median seconds and peak resident memory in MiB per process. Both endpoints count towards the number of states. Byte counts for each distinct module were stable across rounds.

| Moves per interval | States | Source bytes | Compiled bytes | Compile s | Replay s | Compile MiB | Replay MiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 129 | 204,262 | 2,510,272 | 5.386 | 5.505 | 337.6 | 239.3 |
| 256 | 65 | 120,736 | 1,548,392 | 5.136 | 5.521 | 317.7 | 280.1 |
| 512 | 33 | 77,244 | 1,007,480 | 5.326 | 5.838 | 343.4 | 295.1 |
| 1,024 | 17 | 50,798 | 662,408 | 5.610 | 6.234 | 379.6 | 371.3 |
| 2,048 | 9 | 35,524 | 455,520 | 6.325 | 6.937 | 507.7 | 472.5 |

A positive change means greater wall time or more bytes than the 256-move control. Time per move is in microseconds. Each timing ratio is computed within a round, then summarised by the median across six rounds.

| Moves per interval | Compile µs/move | Replay µs/move | Source B/move | Compiled B/move | Compile change | Replay change | Compiled change |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 328.7 | 336.0 | 12.47 | 153.21 | +1.48% | −4.13% | +62.12% |
| 256 | 313.5 | 337.0 | 7.37 | 94.51 | reference | reference | reference |
| 512 | 325.1 | 356.4 | 4.71 | 61.49 | +1.04% | +5.49% | −34.93% |
| 1,024 | 342.4 | 380.5 | 3.10 | 40.43 | +9.21% | +12.74% | −57.22% |
| 2,048 | 386.0 | 423.4 | 2.17 | 27.80 | +22.73% | +24.87% | −70.58% |

Intervals of 1,024 and 2,048 took longer than the control mean for both operations in every round. At 2,048, separate replay also needed 68.69% more peak resident memory by the median paired ratio. At 128, the median replay time improved by 4.13%, but individual differences ranged from 7.82% faster to 13.22% slower. Its compiled file was 62.12% larger.

The two tables summarise different quantities. Dividing the medians in the first table can give a different result from taking the median of the paired ratios in the second.

## Comparison design and limitations

One round includes 128, 512, 1,024 and 2,048 moves per interval and two byte-identical controls at 256. The driver uses a six-row Williams design with fixed SHA-256 permutations of the treatment labels and the rows. Each label appears once in each position. Across the six rounds, each ordered pair of distinct labels appears exactly once in adjacent positions of the same round. Counting the two controls as a single method would lose that balance.

For each round and metric, the control value is the mean of the two 256 runs. The 256 row uses the median of those six means. The within-round control gap is the absolute difference of those runs divided by their mean. The gap ranged from 0.02% to 15.23% for compilation (median 1.73%) and from 0.67% to 14.73% for replay (median 2.68%). These descriptive comparisons concern one trajectory and one machine. The gap is a check on timing variation, with no statistical significance threshold implied.

Two warm-ups at 2,048 and 256 preceded the timed runs. All 36 runs compiled and passed separate kernel replay. Each uses a fresh directory and compiler process, then a fresh `leanchecker` process against built imports. Compilation already includes kernel checking. Startup and imports are timed. The Python walk, source generation and build of shared dependencies are excluded. The byte counts include the entire module source and `.olean` file. Process peaks come from `wait4` and should be budgeted per concurrent worker.

The shared Apple M5 Pro had 18 CPU cores and 48 GiB of memory. The benchmark used Lean 4.37.1 with two Lean threads and Python 3.13.12. The sampled one-minute load average ranged from 3.605 to 5.582, with median 4.741. No spacing above 2,048 is covered by this comparison.

## Reproduction

From `studies/atlas-cohort` run

```sh
python3 -B benchmark_spacing.py
python3 -B verify_spacing.py
```

The M2 reproduced the audit report byte for byte from the saved M5 measurements. The timings remain empirical and were collected only on the M5. Tests rejected 30 malformed input variants. The first command reconstructs the state sequence, timed sources, hashes and balanced order. It checks the recorded metadata and recalculates the tables' inputs.

The [second command](verify_spacing.py) recompiles each of the five distinct timed sources unchanged. For each spacing a separate Lean file imports the resulting `Control.olean` and applies [`Spacing.complete`](Frontier1296/Spacing.lean) to `Control.replay`. Lean checks that the rule, frame and both complete states agree by definitional equality with the previously proved walk. All five proofs thus extend the same walk from blank to move 262,144. The timings exclude this additional check.

To time a new run on macOS or Linux with the pinned Lean toolchain and Python 3.10 or later, select a fresh output path.

```sh
python3 -B benchmark_spacing.py --run > /tmp/turmite-spacing.csv
python3 -B benchmark_spacing.py --input /tmp/turmite-spacing.csv
```
