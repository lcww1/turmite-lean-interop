# Splitting repacking and support proofs by rows

[Reusable lemmas](Repack.lean) · [Measurements](repack-benchmark.csv) · [Driver](benchmark_repack.py) · [Proof comparison](verify_repack.py) · [4,194,304 moves](MEGA4.md) · [8,388,608 moves](MEGA8.md) · [Progress](PROGRESS.md)

**Splitting into 16-row proofs cut peak memory during kernel replay by 89% for repacking and 86% for counting.** Repacking took about the same time to replay. Counting took longer in one round and less time in the other. Compiling with direct joins cost considerably more time. In a single follow-up, limiting unfolding at the joins also brought compiler memory below 660 MiB for both tasks.

## What all three layouts establish

The [control](MEGA4.md) reaches (68, −48) facing south at move 4,194,304. Its aligned frame covers [−104,104) × [−104,120). A more compact frame at the same west edge covers [−104,104) × [−92,116). Shifting the south edge by 12 cells changes the alignment of every row relative to the 16 × 16 tiles.

* **Transfer** checks all 46,592 cells of the original 208 × 224 frame. This includes the twelve rows below the compact frame and the four above. It checks containment of the compact frame and agreement of the two poses once. Outside the original frame both decoded fields are zero. The result is equality of the two complete states by the [original repacking theorem](Octa/Repack.lean).
* **Population** counts nonzero phases on all 43,264 cells of the compact 208 × 208 frame. The [support enumeration](Mega4.lean) identifies this sum with the size of a duplicate-free list containing exactly the nonzero cells of the infinite tape. The result is **29,966**, distinct from the numerical count of 31,895 departure sites.

A uses one row interval for each task. This is a controlled baseline using the same row functions as the segmented proofs, timed independently of the complete `Mega4` build. B and C divide transfer into 14 intervals and population into 13, each 16 rows high. Both prove the following counts from south to north.

```text
999  2190  2507  2644  2927  2857  2831  2827  2673  2464  2328  2008  711
```

All three use `decide +kernel` on exactly the same [row definitions](Repack.lean). The whole-frame version uses a single range starting at zero. Each segmented version gives each leaf its own theorem and joins the leaves in a balanced tree. The type of each join enforces that the right interval starts where the left ends. The root must start at zero and cover the required height. All leaves for a task stay in one Lean module and are elaborated serially. The module count stays fixed.

C adds one local instruction after the leaves and before the joins.

```lean
attribute [local irreducible] Repack.equalRows Repack.countRows
```

This tells the elaborator to avoid unfolding the row functions when matching the types in the tree. It can check that the indices agree by arithmetic. The leaf proofs have already been checked, and the kernel still checks every application of the join theorems. There is no change to the shared definitions or to their behaviour in client modules.

## Reuse

Run `lake build Repack` in `studies/atlas-cohort`. This example writes a single nonzero phase at the first cell of the second tile, then joins strips of unequal lengths.

```lean
import Repack
open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay

namespace Example
def frame : Replay.Frame := ⟨0,0,1,33,4⟩
def tape : Snapshot := {initial with board := initial.board.write 1 1}
theorem first : Repack.countRows frame tape 0 16 = 0 := by decide +kernel
theorem last : Repack.countRows frame tape 16 17 = 1 := by decide +kernel

attribute [local irreducible] Repack.countRows
example : Repack.countRows frame tape 0 frame.height = 1 :=
  Repack.joinCount first last
end Example
```

To compare two snapshots, join adjacent `Repack.equalRows` checks with `Repack.joinEq`. Apply `Octa.Repack.decode_eq` to the result of `Repack.check`. For an exact nonzero count, rewrite the target using `SnapshotCells.length` and `List.range_eq_range'`, then supply the root of the count tree. [Mega8](Mega8.lean) uses the same count lemmas on its larger endpoint. Its 256 × 256 final frame was already compact, so only the count needed splitting. The shift, dimensions and final strip length can all change. Neither join needs a whole number of tiles.

## Measurement protocol

For each layout, the two timed modules import a precompiled file with both complete frames and snapshots. Their shared input contains 79,217 bytes of Lean source. A separate Python walk constructs these snapshots by rotating an integer direction vector, counting visits without reduction and taking residues at the endpoint. Neither timed module imports the earlier endpoint or support proofs. A later [bridge](verify_repack.py) checks both concrete snapshots and both frames against the Lean control before using each measured proof to recover the endpoint and exact support cardinality from blank.

The driver launches Lean on the transfer module, replays that module with `leanchecker --verbose`, then does the same for the population module. Each row of the CSV records one process. Elapsed time includes process startup. Memory is the peak resident set size reported by `wait4` for that process, including the Lean runtime and imported data. It includes shared pages and cannot be used to deduce the heap size or the memory needed by the whole machine. Replay uses the already compiled dependencies. Generation, preparation of inputs, an initial 16-row warm-up in both tools and the bridge are outside the timed measurements.

We ran A then B in the first round and B then A in the second, giving 16 timed processes. After observing the cost of elaborating B, we ran C once in a separate session with the same warm-up. This adds four exploratory measurements. C has no matched control or replication. A preliminary run on a 16 GB M2 stopped under memory pressure before finishing the first full-frame measurement. All recorded measurements come from the M5 Pro.

## Results

The 18-core M5 Pro ran macOS 27.2, Lean 4.37.1 and Python 3.13.12. We set `LEAN_NUM_THREADS=1` and `Elab.async false`. Other proof jobs ran concurrently. The sampled one-minute system loads ranged from 7.4 to 30.9 for A and B, and from 6.9 to 9.1 for C. The times are unadjusted.

The A and B entries are medians of the two runs. C shows one observation per row. Memory is in MiB and time in seconds. Compilation includes elaboration and kernel checking.

| Process | A MiB | B MiB | C MiB | A s | B s | C s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transfer compilation | 5,565.6 | 3,417.6 | 659.5 | 39.33 | 103.60 | 24.92 |
| Transfer replay | 5,528.0 | 622.1 | 622.0 | 35.88 | 35.82 | 29.65 |
| Population compilation | 3,365.9 | 2,079.4 | 530.8 | 18.60 | 54.17 | 15.65 |
| Population replay | 3,322.5 | 460.8 | 461.7 | 19.70 | 18.86 | 16.70 |

We calculated the relative change from A to B within each round. These ranges show the two observations in increasing order.

| Process | Change in peak RSS | Change in wall time |
| --- | ---: | ---: |
| Transfer compilation | −38.69% to −38.50% | +133.49% to +211.60% |
| Transfer replay | −88.75% in both rounds | −0.24% to −0.08% |
| Population compilation | −38.26% to −38.18% | +164.92% to +211.40% |
| Population replay | −86.15% to −86.11% | −15.94% to +4.93% |

Across the two proof modules, total Lean source sizes for A, B and C were 926, 3,912 and 4,040 bytes. Compiled modules occupied 20,272, 65,504 and 65,632 bytes respectively. These totals exclude the common input module and its dependencies.

The most consistent effect was the reduction in replay memory. Both comparisons on each task agreed within 0.05 percentage points. B took more than twice as long to compile as A in all four comparisons. C brought compiler memory close to the replay peak on each task. A useful next test is to alternate B then C and C then B on the same host under similar load. The single C trial is insufficient to establish a speed advantage.

The new row checks need no additional sharing of tile definitions between trajectory blocks. Keep independently edited blocks local by default. For adjacent blocks that are normally imported together, the [pairwise sharing study](INCREMENTAL.md) measures the separate trade-off between source bytes and rebuilding after edits.

## Reproduction

Run in `studies/atlas-cohort`.

```sh
python3 -B benchmark_repack.py
python3 -B verify_repack.py
python3 -B benchmark_repack.py --run > /tmp/repack-new.csv
python3 -B benchmark_repack.py --input /tmp/repack-new.csv
```

The first command regenerates the modules, fingerprints the helpers and inputs and audits the stored results. It runs without building Lean modules. The second builds and kernel-replays each variant, then checks the bridge and audits its axiom dependencies. All three layouts passed. In each case the input equality required no axioms. The endpoint and support proofs used only `propext`, `Classical.choice` and `Quot.sound`. Small Lean checks also exercise a mismatch across a tile boundary, a changed pose, a shifted frame and a one-cell support. A deliberate one-row overlap has the right numerical sum and is rejected at the join.

The last two commands collect and audit new measurements on macOS or Linux. Add `--rounds 4` to `--run` to double the paired trials. The proofs have no performance threshold.
