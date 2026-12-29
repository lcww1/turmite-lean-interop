# Dense and sparse replay on two known highways

[Moving-window follow-up](MOVING.md) · [Reusable API](../../docs/SparseReplay.md) · [Atlas bridge](Sparse/Bridge.lean) · [Raw measurements](sparse-benchmark.csv) · [Benchmark](benchmark_sparse.py) · [Four priorities](PROGRESS.md)

**Keep dense replay as the default for these walks.** Tiling helps when the immediate problem is large source literals on mostly empty boards. In both padded tests it also produced larger compiled modules and higher peak memory. The longer walk took substantially more time to check and replay with tiles.

## Mathematical checks

| Rule | Blank moves | Segments | Least positional lag | Drift | Conclusion |
| --- | ---: | ---: | ---: | --- | --- |
| [LR](Sparse/LR.lean) | 9,977 | 39 | 104 | (2,−2) | Rigid |
| [LLLLLLRRLRL](Sparse/LLLLLLRRLRL.lean) | 177 | 3 | 148 | (2,2) | Flexible |

Both sparse certificates establish the complete blank walk to the same clock as the [dense certificates](SHORT.md). Each case reuses the panel, cutoff and period evidence. It derives the entrance from a separate tiled execution via `Window.sparse_entry`. The classification uses `Evidence.of_sparse`. Only the final comparison theorem `same_state` needs the earlier dense execution. It identifies the **entire infinite endpoint state**, including cells off the highway. These are two existing results checked a second way.

The [generator](generate_sparse.py) cross-checks the pose, clock and packed tape of every proposed checkpoint against the dense generator before converting it. The kernel independently reduces each segment. [Negative tests](Sparse.lean) check a changed cell away from the head, incorrect heading and clock, duplicate checkpoint, redundant zero branch, departure out of bounds and insufficient phase width. An arrival just outside the frame is permitted.

Separately, [`of_tile`](../../TurmiteInterop/ReplayTile.lean) carries a 16 × 16 dense prefix to a tiled frame padded by any whole number of tiles in each direction. [`tiled_prefix`](Frontier256/Checked.lean) applies it to all 297 checked prefixes. The [171 new panel classifications](FRONTIER256.md) are independent of this benchmark. Their blank-path conclusions still require the proposed entrances. The benchmark frames are separate experiments and need not share the 297 prefixes’ tile origin.

## Measurements

Three repetitions on an Apple M2 with 16 GB of memory, Lean 4.37.1 and two Lean threads, 29 December 2026. Values below are medians. Sizes were constant across repeats. The original frames are 8 × 8 with four bits per phase and 49 × 45 with one bit per phase. The wider frame is the same square [−64,64)² for both walks.

| Rule | Frame | Format | Literal bytes | Compiled bytes | Compile s | Replay s | Compile MiB | Replay MiB |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| LLLLLLRRLRL | 8 × 8 | Dense | 174 | 56,904 | 0.309 | 1.969 | 255.0 | 204.5 |
| LLLLLLRRLRL | 8 × 8 | Tiled | 336 | 61,200 | 0.373 | 1.844 | 257.2 | 207.2 |
| LLLLLLRRLRL | 128 × 128 | Dense | 25,608 | 71,192 | 0.476 | 2.202 | 255.7 | 205.6 |
| LLLLLLRRLRL | 128 × 128 | Tiled | 2,533 | 108,400 | 0.544 | 2.086 | 267.8 | 235.9 |
| LR | 49 × 45 | Dense | 19,344 | 281,464 | 3.623 | 5.815 | 280.8 | 235.4 |
| LR | 49 × 45 | Tiled | 22,682 | 674,472 | 13.099 | 14.381 | 325.7 | 303.0 |
| LR | 128 × 128 | Dense | 101,359 | 321,896 | 5.028 | 6.587 | 279.4 | 237.4 |
| LR | 128 × 128 | Tiled | 31,323 | 982,136 | 28.830 | 30.497 | 355.7 | 322.1 |
| Trivial proof | — | Baseline | 0 | 3,024 | 0.274 | 2.204 | 238.8 | 196.5 |

The timed `Control` module contains the literal rule, frame, checkpoints, segment proofs and their composition. Each encoding uses the same imports, phase width, boundaries and balanced proof tree. The generator runs outside the timer. Neither proof imports the walk from the study. The measurements exclude the Atlas entrance and classification proofs. The wider frames are storage tests on the same walks.

Literal bytes count UTF-8 snapshots including the pose. Compiled bytes count the entire `.olean` file, which also includes definitions and metadata. Compile time includes elaboration and kernel checks. Replay time measures `leanchecker` on the new module against the built library. Both include startup and imports or module search. Each memory column gives the median of per-process peak resident sizes from `wait4`.

For LR in the wider frame the source literals shrank by **69%**, but the compiled module grew to **3.05 times** the dense size. The median checker process took **4.63 times** as long. On the shorter walk the wider source literals shrank by **90%**. Both original frames had larger literals with tiling.

The machine also ran other builds. The test alternated which format ran first between trials. A separate baseline uses the same import and a trivial proof. The four short-walk replay medians are at or below this noise level, with one only 0.002 seconds below the baseline of 2.204 seconds. Subtracting that baseline would produce negative durations, so the table reports raw times. Treat the timings as exploratory. These two examples cannot establish a break-even board size or the cost of hundred-million-step proofs.

## Reproduce

From this study directory, run the following commands with Python 3.10 or newer on macOS or Linux.

```sh
python3 -B verify_sparse.py --fresh
python3 -B benchmark_sparse.py --repeats 3 > trials.csv
python3 -B benchmark_sparse.py --baseline-only --repeats 3 > baseline.csv
```

The verifier regenerates both inputs, builds the modules, audits 79 declarations and replays the full dependency closure. The benchmark times the isolated control modules. The [recorded CSV](sparse-benchmark.csv) concatenates the 24 trials and three baseline rows under one header. The [original examples](SHORT.md#provenance) give discovery and source credits.
