# Verifying long bridges in parts

[Completed control](MEGA100.md) · [Quarter checker](verify_bridge_blocks.py) · [Warm benchmark](benchmark_bridge_batches.py) · [Period-172 certificate](Bridge172.lean)

## What each worker proves

The last large bridge of `LLRRRRLRRLRLRLRR` has 616 blocks of 16,384 physical moves. Two blocks split at frame exits, making 618 Lean modules. The [quarter checker](verify_bridge_blocks.py) reconstructs the boundaries independently of the generator, checks the imports and theorem types, and assigns both pieces of a split to the same quarter. Every quarter covers 2,523,136 moves.

| Quarter | Initial clock | Final clock | Modules | Split clock |
| --- | ---: | ---: | ---: | ---: |
| 1 | 92,274,688 | 94,797,824 | 155 | 92,794,292 |
| 2 | 94,797,824 | 97,320,960 | 155 | 95,313,813 |
| 3 | 97,320,960 | 99,844,096 | 154 | — |
| 4 | 99,844,096 | 102,367,232 | 154 | — |

A [guarded segment](Mega88/Guard.lean) verifies a transition from its specified starting state and a bound on every departure. Four successful quarter jobs still leave the [composition](Mega100/LLRRRRLRRLRLRLRR.lean), including the earlier blank history and the two frame changes. [Mega100](Mega100.lean) also verifies the join to the final frame and uses the remaining 8,203 moves to clock 102,375,435. The [complete verification instructions](MEGA100.md#replay-and-verification) cover these obligations.

## Matched warm runs

On an M5 Pro with Lean 4.37.1, each worker used one Lean thread. Other research jobs were active. Each group ran a typed example and an axiom check for every segment via `lean --stdin`, then replayed the modules against their imports via `leanchecker --verbose`. These times exclude building, downloading, cold setup and the aggregate proof.

We ran the first and last modules plus the four exit pieces as three fixed pairs, first serially and then concurrently. Both runs verified the same 65,536 moves. Elapsed time fell from 99.62 s to 59.85 s, a factor of 1.66 in one ordered trial. Individual groups slowed under load. The longest pair took 40.29 s alone and 59.85 s concurrently.

We then selected groups 0, 12, 2, 6, 3 and 9 from each quarter, numbering from zero in the checker’s groups of at most 12 modules. This includes both ends of each quarter and both frame exits. Three concurrent workers covered 282 modules representing 280 whole blocks and 4,587,520 distinct moves, 45.45% of the bridge. The pilot is a subset.

The sample took **32 min 33.18 s elapsed** (2,349 moves/s). The [timing log](bridge-batches.jsonl) lists the end clocks of every module and both timings for each group. The table sums elapsed seconds across groups, so overlapping work contributes to multiple entries.

| Quarter | Modules | Moves | Types and axioms (s) | Kernel replay (s) |
| --- | ---: | ---: | ---: | ---: |
| 1 | 71 | 1,146,880 | 2.25 | 1,673.05 |
| 2 | 71 | 1,146,880 | 2.39 | 1,309.25 |
| 3 | 70 | 1,146,880 | 2.35 | 1,332.98 |
| 4 | 70 | 1,146,880 | 2.09 | 1,225.62 |

Kernel replay accounts for 99.8% of measured group time here. Equal move counts still give uneven durations. This was one ordered sample under changing load, so it cannot isolate an intrinsically slower quarter or predict cold Linux runner time.

## Reproduction

Run in `studies/atlas-cohort`. Planning reads source only. A quarter invocation builds and audits its own dependencies.

```bash
python3 -B verify_bridge_blocks.py --plan
LEAN_NUM_THREADS=2 python3 -B verify_bridge_blocks.py --quarter 1
python3 -B benchmark_bridge_batches.py --plan --rounds 6
```

With the four quarters already built in the pinned environment, the following repeats the timed work. The benchmark consumes existing Lean objects directly. Ensure they match the source checkout before measuring.

```bash
LEAN_NUM_THREADS=1 lake env python3 -B benchmark_bridge_batches.py --workers 3 --rounds 6
```

## The cost of importing the checkpoints

Even the first conditional block imports [Mega100.Shared](Mega100/Shared.lean), which reaches back through 17 earlier `Shared` files. These 18 files contain 233,284,438 bytes of Lean source. The 618 individual block files contain 371,882,361 bytes. Four cold jobs therefore present the compiler with four copies of the shared input, in addition to their disjoint block files. Source size measures duplication only. It does not determine elapsed time.

The new stage uses just one old value, `Mega88.LLRRRRLRRLRLRLRR.at92274688`. The [checkpoint pilot](verify_bridge_anchor.py) supplies that complete proposed board, pose and heading directly. It keeps the definitions needed by the first block, then elaborates the original block body under a separate namespace. This avoids importing any of the 18 shared files in the temporary module. The original files stay untouched.

On an M2 using one Lean thread and previously built library dependencies, the 976,555-byte temporary module took 52.17 s to elaborate and 49.47 s to replay. This establishes one guarded 16,384-move transition starting at the proposed checkpoint. The times include command startup and exclude the C++ proposal and construction of the temporary source. They come from a different machine and workload from the warm sample.

```bash
LEAN_NUM_THREADS=1 python3 -B verify_bridge_anchor.py
```

As a separate check, Lean on the M5 verified that the proposed snapshot equals the original `Mega88.LLRRRRLRRLRLRLRR.at92274688`, including the entire packed board. Both machines generated byte-identical proposals and temporary pilot source. The equality check needs the historical dependency chain and is outside the pilot timings. To include it, run the following in an environment with enough resources for that build.

```bash
LEAN_NUM_THREADS=1 python3 -B verify_bridge_anchor.py --historical
```

For a full release, continue checking the [aggregate](Mega100.lean) on the original sources. For routine CI, first measure the elapsed time and peak memory of just the shared build on the hosted runner. A single producer could provide a commit-specific build to the four consumers on the same platform and pinned toolchain. Each worker should check its inputs, compile its assigned modules and independently replay them. Keep a clean rebuild as a separate check. A future alternative is to use a literal checkpoint per stage, prove its equality to the preceding endpoint once, and reuse the smaller import graph for the individual proof jobs.

## A first certificate for the next bridge

The [survey](short-replay.csv#L95), using Liam Welsh’s [Atlas certificate](Frontier/Atlas/LLRRRLLLLLLRRLRL.lean), assigns `LLRRRLLLLLLRRLRL` an entrance at *T* = 100,393,112, period 172 and displacement (2, −2). The [suffix](Bridge172/Blocks.lean) starts at a proposed state at 100,384,768, aligned with a 16,384-move boundary. It verifies nine local 1,024-move blocks. The entrance is 152 moves into the last block, 8,344 moves from the proposed state. The [1,375 entrance comparisons](Bridge172/Suffix.lean) pass at this offset and the test fails at the adjacent two offsets.

The [seeded theorem](Bridge172/Suffix.lean) proves **unconditionally** that the explicit finitely painted state follows a flexible highway with least positional lag 172 after 8,344 moves. The seed starts at (248, −110), facing south.

The [checkpoint theorem](Bridge172/Endpoint.lean) needs equality of the entire decoded state, including position and heading. It works even when the earlier proof uses other frames. Outside the decoded frame all **symbols** are zero. Earlier visits might still have occurred there.

The [corner argument](Bridge172/Separation.lean) handles those hidden visits. A cut is clear if it is later than *T* and no departure at or after it coincides with any departure through *T* + 172 inclusive. The [field test](Bridge172/Field.lean) checks the southeast quadrant *x* ≥ 251, *y* ≤ −256, omitting only (251, −256).

* At *T* + 173, after all early departures, the omitted cell has symbol 1. The rest of the quadrant has symbol 0. Both endpoints are outside the tested region.
* The word contains both turns. The [corner theorem](../../TurmiteInterop/Corner.lean) therefore rules out **all** earlier visits to this region.
* The departures at *T* + 125 and *T* + 597 coincide at the omitted cell. All 172 departures from *T* + 598 lie in the tested region. The drift keeps every subsequent block there.

Thus [Bridge172.sharp](Bridge172.lean) gives the first clear cut at 100,393,710, **conditional on the proposed state at 100,384,768**. Every block of 172 departures beginning at or after this cut contains a cell visited just once in the whole history. This visit conclusion uses the [grouping by full displacement due to Jillhewar and McNamara](../../NOTICE.md#visit-counts-and-atlas-census). The classification from blank is conditional too. The proof does not establish an earliest observation onset or close the missing blank prefix.

```bash
LEAN_NUM_THREADS=1 python3 -B verify_bridge172.py
```

The [verifier](verify_bridge172.py) regenerates the proposals, compares independent numerical replays with both terminal snapshots and the survey receipt, checks the southeast marks, audits 40 declarations and replays the seven new Lean modules. Numerical agreement cannot discharge the prefix hypothesis.

## Reuse

* `import Bridge172.Endpoint` gives `AtlasFrontier.Handoff.classify_seed` for any valid sparse starting state with a certified segment and a successful finite entrance test. Use `AtlasFrontier.Handoff.hit_of_endpoint` to connect an exact endpoint from blank.
* `import Bridge172.Separation` gives `AtlasFrontier.first_clear_of_corner`. Supply a mixed word translating from *N*, a closed corner with zero symbols after the departures through *N + p*, a last shared cell, and one full block in the corner. The theorem takes explicit hypotheses for the endpoints, the period and preservation by the drift.

Neither import requires the period-172 data.
