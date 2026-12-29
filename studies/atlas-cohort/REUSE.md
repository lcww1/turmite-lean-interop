# Short patch chains and reuse of verified checkpoints

[Study](FRONTIER576.md) · [Lean API](../../docs/CheckpointReplay.md) · [Control measurements](reuse-benchmark.csv) · [Cohort measurements](benchmark-576.csv) · [Review](REVIEW576.md)

**Reuse a stable prefix proof. For short batches start with full snapshots. For long continuations with repeated tile values, try sharing their definitions.** Requiring a full checkpoint immediately after a patch limits the depth of reconstruction. Within that constraint we can minimize the number of values supplied. Every interval still needs replay. A reference to a named value can appear in many full snapshots. Reconstructing a patch can require evaluating earlier expressions.

The separate 16,384-move control from blank gives two practical comparisons. Sharing uses 38.4% fewer data-expression bytes than full literals and produces the smallest compiled module among the five tiled formats tested. A spacing of eight minimizes source size but has the largest median compile and replay times. The comparisons below include substantial timing variation.

## Two continuations from the same proof

The [previous theorem](Patch/LLRRRRLRRLRLRLRR.lean) proves the blank path of `LLRRRRLRRLRLRLRR` through move 16,384. Both continuations keep its exact frame, the square from −24 inclusive to 24 exclusive on both axes, with four bits per phase. Both check 64 intervals of 256 moves and end at `(2, −2)` facing south at move 32,768.

1. [Shared snapshots](Reuse/LLRRRRLRRLRLRLRR.lean) import the prefix theorem and refer to its exact endpoint. Across 576 occupied tile slots in the continuation, 231 new nonzero literals suffice. Five further values come from the original board. Each checkpoint is a complete trie with no references to earlier continuation boards. Data expressions use 69,608 bytes including the named values and references, down from 138,647 for independent full literals. [Negative tests](Reuse.lean) erase an inherited tile, restore a stale value and change the pose.
2. [Mixed checkpoints](Frontier576/Planner.lean) use the same underlying states. A single-pass planner selects 30 patches and 34 full checkpoints. Lean verifies the resulting chain from move 16,384 and confirms the identical final snapshot. The [minimum over successful legal replays](Frontier576/Verified.lean) is **405 values**, compared with 576 full slots. Among layouts attaining this minimum, 30 patches are necessary and sufficient. This alternative is constructed from the full states inside Lean as a cross-check. Its source retains those dependencies. It supplies no evidence of a reduced source size or a faster replay.

The [schedule](Frontier576/Schedule.lean) counts this walk only once. The proposed entrance is at move 102,375,435. The remaining 102,342,667 moves are open. The 16,384-move timing experiment below starts at blank and ends where these two continuations begin.

## An optimal layout on the 77 new walks

Hold the checked state at 256 fixed. The seven later checkpoints are at 512, 768, 1,024, 1,280, 1,536, 1,792 and 2,048 moves. A full checkpoint costs the number of occupied tiles. A patch costs the number of tile values changed since the preceding boundary, including zero writes to delete tiles. Poses and keys are outside this measure.

Every patch must be followed immediately by a full checkpoint, so the last entry is full. This is stricter than just bounding the length of a run. The planner minimizes the sum, then the number of patches. If both scores tie it chooses the full first step. An optimum need not be unique.

| Policy on these seven slots | Values across 77 walks | Meets the policy |
| --- | ---: | --- |
| Full throughout | 1,174 | Yes |
| Full on multiples of 512, patch elsewhere | 1,079 | Yes |
| Individual optimum | **1,072** | Yes |
| Full on multiples of 1,024 | 1,041 | No |
| Full only at 2,048 | 1,028 | No |
| All patches | 952 | No |

[Lean compares the costs of all 21 legal layouts](Frontier576/Profile.lean) for each word. It replays the selected layout and proves the existence of alternatives by a general theorem. The optimized schedules have 55 patches and 484 full endpoints. Of the 77 words, 41 use no patches. The gain over full boards is 102 values (8.7%). The gain over fixed alternation is seven (0.65%). The [independent cell check](verify_576.py) finds 115 individual boundaries with fewer changes than occupied tiles. Many cannot be used together under the policy.

[Direct accounting](Frontier576/Payload.lean) proves that each start is pruned, every equal-length placement can succeed, and no other successful legal chain at these boundaries scores better. Accepted patches are canonical. They have strictly increasing keys and omit redundant writes. The [dynamic programming algorithm](../../TurmiteInterop/CheckpointPlanner.lean) keeps two suffixes, one free and one required to start full. The [verified application](Frontier576/Planner.lean) gives the same 77 plans and handles the longer walk without enumerating its layouts. The scores say nothing about optimal frame size, stride, time or disk usage.

## Timing the 16,384-move control

A spacing of *k* supplies a full board every *k*th boundary and a patch otherwise. Every interval has 256 moves. Spacing 1 supplies full literals throughout. “Shared” supplies full boards with named values. The import-only baseline includes one trivial proof. Times are medians in seconds with ranges in parentheses. The last column lists median compile and replay peak RSS in MiB, respectively. Compiled sizes count the resulting `.olean` only.

| Spacing or method | Stage | Literal B | Source B | Compiled B | Compile s | Replay s | Peak MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| baseline | baseline | 0 | 102 | 3,024 | 0.36 (0.25–0.41) | 3.02 (1.68–3.35) | 239.5 / 197.3 |
| 1 | full | 91,358 | 101,796 | 1,045,336 | 16.94 (7.25–18.60) | 17.90 (8.97–21.36) | 303.9 / 278.3 |
| 2 | full | 68,534 | 81,276 | 1,122,680 | 15.80 (9.73–25.33) | 17.93 (9.26–30.31) | 310.9 / 279.0 |
| 4 | full | 57,840 | 71,733 | 1,140,296 | 15.30 (10.37–30.51) | 20.98 (9.53–38.08) | 309.1 / 279.6 |
| 8 | full | 52,568 | 67,037 | 1,143,152 | 29.61 (11.40–36.36) | 30.46 (18.36–38.34) | 308.9 / 279.9 |
| shared | full | 56,304 | 68,386 | 1,026,208 | 15.47 (14.93–18.05) | 19.57 (19.20–20.25) | 311.8 / 278.1 |

## How much does a checked prefix save?

For spacings 1 and 4 the split experiment compiles and checks a module for moves 0–8,192. A second module imports it, checks moves 8,192–16,384 and appends the first theorem to prove the same full statement. The [report script](report_reuse.py) checks that the split sources contain the identical checkpoint and segment declarations in order. The warm measurement excludes rechecking the prefix and follows it immediately, so filesystem caching may help. It still pays for imports.

| Spacing or method | Stage | Literal B | Source B | Compiled B | Compile s | Replay s | Peak MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | prefix | 29,321 | 34,711 | 498,816 | 12.24 (4.33–12.49) | 14.28 (5.55–17.34) | 283.8 / 258.1 |
| 1 | warm | 62,037 | 67,379 | 588,792 | 10.16 (4.68–15.82) | 12.34 (6.11–13.79) | 299.0 / 265.9 |
| 4 | prefix | 20,106 | 27,193 | 538,904 | 8.24 (4.45–15.43) | 13.27 (5.74–19.23) | 298.4 / 279.7 |
| 4 | warm | 37,734 | 44,834 | 655,640 | 8.25 (5.08–17.77) | 12.63 (5.88–19.36) | 290.6 / 266.6 |

| Spacing | Split source B | Split compiled B | Prefix + warm compile s | Prefix + warm replay s |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 102,090 | 1,087,608 | 22.65 (9.01–28.06) | 28.07 (11.66–29.68) |
| 4 | 72,027 | 1,194,544 | 16.49 (9.53–33.20) | 25.91 (11.62–38.58) |

Adding compilation and replay **within each trial** gives these medians. For spacing 1 the single build took 36.50 seconds, the continuation alone took 23.96 and the two modules together took 50.72. For spacing 4 the figures were 36.28, 20.88 and 42.40 seconds. Reusing an existing prefix saved work on a later extension. Paying for both modules increased the total in each of these six paired trials. Each fresh check of the full dependency closure also needs the prefix.

## Timing the new cohort

The [second comparison](benchmark_576.py) takes all 36 new walks whose selected layouts contain a patch. For the other 41, full and optimized certificates coincide. The test partitions the 36 in roster order into six groups of six and uses all six permutations of the three formats, one per group. Each module imports the same checked seeds. Each format checks 64,512 moves altogether across the 36 suffixes. Sharing here names repeated nonzero tile values within each word. It does not reuse seed literals. The full and mixed variants use the same checkpoint type. All three build proof-carrying `Extended` records.

| Format | Source bytes | Compiled bytes | Compile s | Replay s | Combined s | Groups with lowest combined time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Full | 185,367 | 3,405,856 | 72.736 | 88.767 | 161.503 | 3 |
| Mixed | 164,458 | 3,433,208 | 88.353 | 85.057 | 173.410 | 2 |
| Shared | 163,449 | 3,514,016 | 77.384 | 100.758 | 178.142 | 1 |

These are sums over six modules per format. The mixed layout saved 11.3% of source bytes. The full layout had the smallest compiled total and the shortest combined elapsed time in this pass. **One group reverses the timing comparison.** In group four, mixed took 52.693 seconds against 32.397 for full. In the other five groups together, mixed took 120.717 seconds against 129.106 for full. All groups are retained. We cannot infer a reliable speed advantage for any format from these timings.

## Measurement limits

Both experiments ran on the same 16 GB Apple M2 MacBook Air with the pinned Lean 4.37.1 toolchain and two Lean threads per timed process. Each measurement uses a new temporary module, compiler process and checker process. Compilation includes elaboration, kernel checking and writing a module. The module replay uses ordinary `leanchecker` on its own declarations against built imports. Both include process startup. No baseline is subtracted. The final proof audit separately replays dependencies with `--fresh`.

Other proof jobs ran on the host. Method order was rotated and the machine was not isolated. Three control trials and a single pass on the cohort cannot resolve small performance differences. Source lengths and the recorded compiled sizes are more informative here. Compare timings within an experiment. The [earlier measurements](PATCH.md) used different runs.

## Reproduction

From `studies/atlas-cohort`, reproduce the proofs, check the measurement files and regenerate the tables with

```sh
python3 -B verify_reuse.py
python3 -B verify_576.py --fresh
python3 -B report_reuse.py
python3 -B benchmark_576.py
```

To rerun the measurements on macOS or Linux, choose new output files.

```sh
LEAN_NUM_THREADS=2 python3 -B benchmark_reuse.py --repeats 3 > /tmp/atlas-control-new.csv
LEAN_NUM_THREADS=2 python3 -B benchmark_576.py --run > /tmp/atlas-cohort-new.csv
python3 -B report_reuse.py /tmp/atlas-control-new.csv
python3 -B benchmark_576.py --input /tmp/atlas-cohort-new.csv
```

The recorded CSV files include source hashes, compiled bytes, elapsed seconds and RSS. Verification reconstructs the timed sources and validates measurement structure. No timing threshold is a proof obligation.
