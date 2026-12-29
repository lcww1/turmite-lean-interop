# How much does sharing across proof modules save?

[Measurements](modules-benchmark.csv) · [Driver](benchmark_modules.py) · [Lean checks](verify_modules.py) · [Long control](MEGA.md) · [Spacing study](CROSS.md) · [Progress](PROGRESS.md)

**Share repeated tile values across small batches when source size matters.** In this four-block test, sharing tiles cut source size by **16.52%** and the combined compiled size by **1.06%**. Keeping the boundary snapshots local gave the smallest compiled package. A consumer who only needs the first block pays for the shared definitions used by the other blocks too. For single-block distribution, the local control was smallest.

## Results

| Metric | Local A/B | Shared tiles C | Shared tiles and boundaries D |
| --- | ---: | ---: | ---: |
| All sources, bytes | 200,752 | 167,585 (−16.52%) | 164,464 (−18.08%) |
| All .olean files, bytes | 2,924,240 | 2,893,208 (−1.06%) | 2,911,824 (−0.42%) |
| Basis + Part0 sources, bytes | 49,736 | 61,984 (+24.63%) | 64,081 (+28.84%) |
| Basis + Part0 .olean files, bytes | 721,624 | 841,264 (+16.58%) | 1,023,768 (+41.87%) |
| Compile, s | 12.27 | 12.46 (+3.93%) | 12.41 (−0.47%) |
| Replay, s | 16.45 | 16.67 (+1.90%) | 16.80 (+2.32%) |
| Import Part0, ms | 137.60 | 137.99 (+0.79%) | 137.42 (+0.80%) |
| Import Joined, ms | 136.74 | 137.47 (+1.30%) | 139.11 (+3.02%) |
| Compilation peak, MiB | 343.59 | 340.21 (−1.00%) | 339.74 (−1.11%) |
| Replay peak, MiB | 291.56 | 291.70 (+0.05%) | 298.73 (+2.47%) |
| Part0 import peak, MiB | 219.71 | 219.84 (+0.09%) | 219.87 (+0.10%) |
| Joined import peak, MiB | 220.25 | 220.18 (−0.03%) | 220.33 (+0.02%) |

Size totals count each generated module once, including the shared definitions. The first-block figures count only `Basis` and `Part0`. Both exclude the common prebuilt library. Sharing the three boundary snapshots in D saves another 3,121 source bytes compared with C, but adds 18,616 compiled bytes across the package. The compiled `Basis` grows from 39,224 bytes locally to 199,368 in C and 404,056 in D.

A/B is the mean of two identical controls within each round. The table shows medians across four rounds. Percentages are the median of the four within-round changes relative to A/B, so their signs can differ from a comparison of the displayed medians. All timing comparisons have both positive and negative changes. For example, the change in compile time ranges from −0.92% to +14.55% in C and −1.07% to +5.44% in D. The median absolute gap between controls divided by their mean is 0.60% for compilation, 0.53% for replay and 1.19% for importing `Joined`.

The import probes show similar peak memory in all three layouts. Their whole-process measurements include Lean and its dependencies, so they cannot isolate memory used by new declarations alone. In all four rounds D increased peak replay memory by 2.43% to 2.50% relative to A/B. These measurements cover one rule, one frame and one spacing. They provide no consistent speed advantage or reason to change the [checkpoint spacing recommendation](CROSS.md).

## What changes

The test covers moves **524,288 to 557,056** of `LLRRRRLRRLRLRLRR`. Each layout has a common module `Basis`, four independently compilable proofs of 8,192 consecutive moves and a final module `Joined` that combines those proofs. Each proof checks sixteen intervals of 512 moves with [MovingReplay](../../TurmiteInterop/MovingReplay.lean). The frame stays at 112 × 128 with origin (−56, −56) and four bits per phase.

* **A and B** are byte-identical controls. Each block names tile values repeated within its own snapshots. Only the word and frame go into `Basis`.
* **C** also puts the 94 nonzero tile values needed by multiple blocks into `Basis`. Adjacent blocks each define their own complete boundary snapshot.
* **D** adds the three common snapshots at 532,480, 540,672 and 548,864 to `Basis`, so each is defined once.

The 65 distinct clocks contain 2,997 occupied tile slots. There are 353 distinct nonzero tile values. Of these, 259 occur in one block, 65 in two, 14 in three and 15 in all four. Counting each value once per block gives 491 literals in A or B. Sharing removes 138 literal copies. This comparison starts from a literal snapshot at 524,288. The [production generator](generate_mega.py) additionally reuses values from an imported endpoint and usually assigns 16,384 moves per block.

## Equivalence to the existing proof

The driver starts from blank and reconstructs the snapshots by rotating a direction vector and recording unrestricted visit counts. An independent walk with modular phases and an integer heading matched all 65 snapshots, ending at (22, 12) facing south with 7,406 nonzero cells.

The measured modules import only library code and one another. Outside the timings, [the verifier](verify_modules.py) recompiles all three distinct sets of sources unchanged. For each layout Lean checks all 68 block endpoint occurrences, including both uses of each shared boundary, against [the first](Mega/Block540672.lean) and [second](Mega/Block557056.lean) proof blocks in Mega. Each equality checks the pose and complete sparse board by kernel reduction. The verifier instantiates the combined proof at the original word, frame, clock and endpoints, then appends it to [Octa's blank prefix](Octa/LLRRRRLRRLRLRLRR.lean). Both resulting theorems pass the standard axiom audit. The experiment adds zero moves to the coverage schedule.

## Measurement protocol

An untimed run of A warmed the toolchain. The four timed rounds used `ABDC`, `BCAD`, `CDBA` and `DACB`. Each label occupied each position once. Each ordered pair of different labels appeared once in consecutive positions within a round. Every trial had a fresh directory. Six new Lean processes serially compiled the proof package including `Basis` and `Joined`. Six new `leanchecker` processes each replayed the declarations of one module against built imports. Another six processes compiled one-line import files, alternating between `Part0` and `Joined` three times. The CSV records all 288 processes. Source hashes and sizes on replay and import rows refer to the named module.

The run used an 18-core Apple M5 Pro with macOS 27.2, Python 3.13.12, Lean 4.37.1 and two Lean threads. The sampled one-minute load ranged from 2.884 to 5.381 with median 4.426. A second tabulation on the M2 matched all per-round summaries. Validation rejected 38 malformed tables.

Compilation includes Lean's kernel check. Both compilation and replay include startup and imports. Import probes include process startup, reading the one-line file and loading transitive dependencies. They use the existing file cache. Source generation, the library build and comparison with Mega sit outside the measurements. Peak resident memory comes from `wait4` for each child. The reported compile and replay times are serial sums with the maximum child RSS. The two import measurements each use the median of three process runs.

## Reproduction

From `studies/atlas-cohort` with the pinned Lean toolchain and Python 3.10 or later, run

```sh
python3 -B benchmark_modules.py
python3 -B verify_modules.py
```

The first command regenerates the scheduled sources and validates hashes, lengths, process order, settings and measurements before calculating statistics. The second checks the proof correspondence. To collect a fresh series on macOS or Linux, use a new output path.

```sh
python3 -B benchmark_modules.py --run > /tmp/atlas-modules.csv
python3 -B benchmark_modules.py --input /tmp/atlas-modules.csv
```
