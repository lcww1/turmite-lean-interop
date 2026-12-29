# How much memory does a Lean repack need?

[Frame theorem](Balance/Encode.lean) · [Exact minima](Balance.lean) · [Driver](benchmark_balance.py) · [Proof checks](verify_balance.py) · [4,194,304 moves](balance-4194304.csv) · [8,388,608 moves](balance-8388608.csv) · [Previous test](REPACK.md)

**Use 16-row proofs and mark the row functions locally irreducible when joining them.** At 8,388,608 moves this brought median peak memory for compiling a transfer down to **753.9 MiB**, from 7,437.8 MiB for one whole range and 4,594.5 MiB for ordinary strips. Splitting the proof already delivered the replay memory saving. The local setting mainly helped compilation.

## Which snapshots are possible?

To reuse the general theorem alone, use `import Balance.Encode` in the study. This imports only [sparse replay](../../TurmiteInterop/SparseReplay.lean) and its dependencies.

A frame specifies a southwest corner, width, height and bit width. A sparse snapshot stores a rectangular tape in 16 × 16 tiles, plus the position and heading. For an arbitrary physical state, [`encodable_iff`](Balance/Encode.lean) proves that a snapshot of a given frame exists exactly when both conditions hold.

1. Every cell with nonzero phase lies in the rectangle.
2. Every phase is strictly below 2 raised to the bit width.

For sufficiency, `encode` starts with an empty trie and puts the requested phase at every in-frame site. The sparse write theorem proves each read correct, including on partial boundary tiles. Outside the rectangle every phase is zero. The construction prunes blank subtrees. The pose may lie outside the rectangle. The theorem also covers empty rectangles and zero bits. It concerns a single endpoint and imposes no requirements on the earlier walk.

### Two applications

Apply the theorem to the blank walk of `LLRRRRLRRLRLRLRR`. [`Four.possible` and `Eight.possible`](Balance.lean) give necessary and sufficient conditions for **every** frame at each clock. Its rectangle must contain the indicated inclusive box and it must have at least four bits per cell.

| Moves | Minimum west to east | Minimum south to north | Minimum size | Logical cells | Witness requiring four bits |
| ---: | --- | --- | --- | ---: | --- |
| 4,194,304 | −104 to 96 | −92 to 112 | 201 × 205 | 41,205 | Phase 15 at (−1, 0) |
| 8,388,608 | −134 to 118 | −110 to 135 | 253 × 246 | 62,238 | Phase 13 at (0, 0) |

The lower bounds on support come from the [earlier](MEGA4.md) and [later](MEGA8.md) control proofs. The encoder gives attainment. `Four.minimum` and `Eight.minimum` prove that equality in area forces these origins and dimensions. Extra bits or unused trie slots can still vary.

```lean
import Balance
open TurmiteInterop
open AtlasFrontier

#check Balance.encodable_iff
#check Balance.decode_encode
#check Balance.Four.minimum
#check Balance.Eight.minimum

example : ∃ a, Mega8.finish = SparseReplay.decode ⟨-137,-118,256,256,4⟩ a := by
  rw [Balance.Eight.possible]
  decide
```

## Two actual changes of origin

The benchmark constructs fresh complete tapes by rotating a direction vector and counting visits from blank, using four bits for each phase. Lean checks them against the verified endpoints. No timed module imports a proof of the answer.

| Moves | Transfer from | Transfer to | Sites compared | Sites counted | Nonzero |
| ---: | --- | --- | ---: | ---: | ---: |
| 4,194,304 | 208 × 224 at (−104, −104) | 208 × 208 at (−104, −92) | 46,592 | 43,264 | 29,966 |
| 8,388,608 | 256 × 256 at (−136, −120) | 253 × 246 at (−134, −110) | 65,536 | 62,238 | 46,183 |

The smaller trial keeps the [previous comparison](REPACK.md) byte-for-byte. Its destination is minimal under the whole-tile restriction. At the later clock the aligned frame is already optimal in whole tiles, so the experiment deliberately repacks to the smallest **logical** box. Moving the origin by (2, 10) changes both tile alignments. It removes 3,298 logical cells but still spans 16 × 16 tiles. That difference does not predict a saving in stored bytes.

The large population proof has fifteen strips of 16 rows and a final strip of six. The successive counts from south to north are

```text
1020  2547  2963  3101  3335  3518  3587  3632
3736  3655  3471  3296  3274  2831  2055   162
```

Rounding the height down to a multiple of 16 would lose 162 nonzero phases. The transfer checks all source cells, including cells beyond the destination edges. The population proof counts the destination's nonzero phases, independent of unused tile slots.

## Balanced comparison

* **A** checks one whole range in a single kernel decision per task.
* **B** checks independent strips and combines them with [`joinEq` or `joinCount`](Repack.lean). The type of each join enforces adjacency.
* **C** uses the same leaves and join tree as B. After checking the leaves it marks `Repack.equalRows` and `Repack.countRows` locally irreducible. This keeps type matching at joins from unfolding the row computations. The kernel still verifies the proof.

At the earlier clock we ran B C A followed by A C B. At the later clock we ran A C B followed by B C A. Thus every pair appeared in both orders within each trial series. C always occupied the middle position. Reversal controls the direction of pair order without estimating a separate middle-position effect.

Each clock had one warm-up on its first 16 rows. Each layout then used a fresh directory and freshly compiled inputs. The four timed processes, in order, compiled the transfer, replayed it with `leanchecker`, compiled the population count and replayed it. Times include process startup and imports. The shared input compilation and later linkage to the verified walks were outside these measurements. `os.wait4` supplied the peak resident set of each process. Memory is given in MiB. Times are wall seconds.

Both series started on 29 December 2026 and overlapped on one 18-core M5 Pro during other proof work. The machine ran macOS 27.2, Lean 4.37.1 and Python 3.13.12. Each series was serial internally, with one Lean thread and asynchronous elaboration disabled. The one-minute load samples at process boundaries ranged from 4.77 to 32.58. The CSV files retain these samples, versions, timestamps, input and source digests, and compiled sizes. Comparisons are within a clock and stage. Two rounds show the observed direction and magnitude. Timing on other workloads or hosts remains uncertain.

## Results

Entries are medians of two observations. A compilation includes elaboration and kernel checking. A replay uses `leanchecker` on the compiled module. For relative changes we first divide each difference by that round’s baseline, then report the median or both endpoints of the range.

### 4,194,304 moves

| Process | A MiB | B MiB | C MiB | A s | B s | C s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transfer compilation | 5,571.6 | 3,416.5 | 640.8 | 46.90 | 90.09 | 38.04 |
| Transfer replay | 5,520.2 | 622.5 | 614.0 | 48.93 | 36.75 | 39.87 |
| Population compilation | 3,349.9 | 2,079.6 | 517.9 | 26.50 | 60.94 | 21.86 |
| Population replay | 3,257.3 | 461.9 | 458.1 | 28.94 | 23.54 | 22.85 |

Relative to B, C cut peak compilation memory by 80.71–81.78% for transfer and 74.47–75.73% for counting. Its transfer compilation took 43.41–65.90% less time. The time to replay the transfer varied in both directions, from 1.45% less to 21.50% more.

### 8,388,608 moves

| Process | A MiB | B MiB | C MiB | A s | B s | C s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transfer compilation | 7,437.8 | 4,594.5 | 753.9 | 119.44 | 182.00 | 52.52 |
| Transfer replay | 7,568.3 | 713.0 | 713.0 | 68.83 | 61.25 | 51.71 |
| Population compilation | 4,791.1 | 2,799.1 | 573.2 | 39.44 | 92.33 | 30.70 |
| Population replay | 4,754.2 | 526.4 | 509.4 | 40.60 | 31.90 | 33.23 |

Relative to the whole-frame proof, C reduced peak memory by a median of 89.85% for compiling the transfer and 90.58% for replaying it. The paired reductions in peak compilation memory from B to C were 83.38–83.80% for transfer and 79.11–79.93% for counting. Changing the join had little effect on transfer replay memory, which stayed within 0.04% between B and C in both rounds.

The whole-frame transfer compiled in 58.65 seconds in one round and 180.22 in the other. Other proof work was active and the machine was using swap during the slower run. A comparison on a quieter machine would help quantify the time cost. We recommend C on the strength of the memory results.

## What changed in the proof?

The two segmented versions gave the same compiled theorem expressions. We read Lean’s declarations from the `Transfer` and `Population` modules, including auxiliaries introduced by `decide +kernel`. For each theorem we compared its name and Lean’s `repr` of its universe parameters, type and proof term. We sorted the records to ignore declaration order.

The representations agreed across both rounds on all **58 declarations** at 4,194,304 moves and **68 declarations** at 8,388,608 moves.

There was a small storage cost. The compiled transfer and population modules together occupied 20,272 bytes for A at either clock. The B totals were 65,504 and 74,192 bytes, respectively. Each C pair occupied 128 bytes more than B. The local setting changes how Lean constructs the join, while the kernel replays matching terms. This comparison is a diagnostic for the pinned toolchain. Proof validity comes from Lean’s kernel.

### Checks on the measured runs

All **48 processes** succeeded. For each of the twelve layout runs we compared all three Lean sources byte for byte with regenerated inputs and proof modules. We then imported the measured modules and checked three more declarations. They identify the starting snapshot with the certified input, recover the endpoint from the full blank walk and prove the exact cardinality of its nonzero support. The latter two use only `propext`, `Classical.choice` and `Quot.sound`. The input checks use no axioms.

We also checked the data reader by changing one field at a time in each record and by swapping every adjacent pair of records. It rejected all 599 malformed cases per clock. These tests check the data format and schedule. Timing and resident memory are empirical measurements.

## Reproduction

From `studies/atlas-cohort` with Python 3.10 or later and Lean 4.37.1, run

```sh
python3 -B verify_balance.py
python3 -B benchmark_balance.py
```

The first command builds and kernel-replays the two new Lean modules against built dependencies. It audits eleven declarations and seven examples, including the partial edge, an out-of-frame head, insufficient bits, a lost column and a shifted box. Add `--fresh` for the whole import closure, including all previous control blocks. The second command regenerates both sets of inputs and proof sources and audits the 48 CSV records.

To independently build and kernel-replay the six pairs of timed modules, link them to the certified blank walks, audit their results and compare the compiled expressions, run

```sh
python3 -B verify_balance.py --layouts all
```

To limit the proof check to the smaller-memory variant at the later endpoint, use `--layouts C --clock 8388608`. For new measurements on macOS or Linux, use new output paths and run each clock separately.

```sh
python3 -B benchmark_balance.py --run --clock 4194304 > /tmp/balance4.csv
python3 -B benchmark_balance.py --clock 4194304 --input /tmp/balance4.csv
python3 -B benchmark_balance.py --run --clock 8388608 > /tmp/balance8.csv
python3 -B benchmark_balance.py --clock 8388608 --input /tmp/balance8.csv
```

The timing driver treats a failed proof or unexpected kernel replay as an error. It sets no threshold on time or memory.
