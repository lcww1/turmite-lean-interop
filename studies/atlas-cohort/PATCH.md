# How much does a relative checkpoint save?

[Next 77 cases](FRONTIER576.md) · [Checkpoint reuse](REUSE.md) · [Lean API](../../docs/PatchReplay.md) · [106 frontier cases](FRONTIER420.md) · [Moving replay](MOVING.md) · [Review](REVIEW420.md) · [Four priorities](PROGRESS.md)

**A patch can shorten the input without making the proof cheaper to check.** In the 16,384-move comparison from blank, giving a full tiled snapshot every eighth time reduced the checkpoint literals by 42.5% relative to full tiled snapshots at every boundary (52,568 versus 91,358 bytes). The compiled module grew by 9.4%. The observed median replay process times were 32.91 and 25.65 seconds respectively. The ranges overlap and the machine was busy. These timings are exploratory.

For routine checking on these compact boards, dense and moving replay remain good defaults. Relative checkpoints are useful when input size or reuse of unchanged tiles matters.

## What the verifier checks

[PatchReplay](../../TurmiteInterop/PatchReplay.lean) accepts the pose and an ordered list of changed tile numbers with their new packed values. It applies these writes to the previous snapshot. It then checks that the entire reconstructed state equals the result of [moving replay](../../TurmiteInterop/MovingReplay.lean). The proof covers every departure and the final infinite state. A zero write deletes an occupied tile. The next checkpoint can freely mix a full snapshot or another patch.

Three distinctions matter.

1. A changed tile is a tile with different **endpoint values**. Visits that cancel by the next checkpoint need no entry. The [validity and uniqueness proofs](../../TurmiteInterop/PatchReplay.lean) rule out duplicate, redundant and out-of-order entries. They also identify the exact set of changed keys. The [test cases](Patch.lean) exercise deletion, off-path changes, stale inputs, omission, ordering, wrong pose and wrong length.
2. A full sparse endpoint stores every nonzero tile, plus tree structure. [TileSupport](../../TurmiteInterop/TileSupport.lean) proves that each nonzero key is counted once, including in trees with redundant zero branches. An occupied tile can have many cells. Neither writes nor occupancy counts physical memory accesses.
3. [PatchDiff](../../TurmiteInterop/PatchDiff.lean) constructs a patch from two snapshots. Lean proves that conversion preserves the result of the full moving checker on pruned inputs. Comparing against independent full snapshots, the Lean constructor reproduced all 360 patch literals in this study. Verification of the retained segments uses the compact literals directly.

## The retained proofs

| Proof | Intervals | Full snapshots supplied | Patches supplied | Tile values supplied / full | Literal bytes supplied / full |
| --- | ---: | ---: | ---: | ---: | ---: |
| 106 extensions, move 256 to 1,024 | 318 | 0 | 318 | 402 / 424 | 90,064 / 112,836 |
| One continuation, move 4,096 to 16,384 | 48 | 6 | 42 | 212 / 396 | 46,339 / 83,954 |

Both rows exclude the reused starting proof. The full alternative at each endpoint is the same pruned sparse snapshot on the same 48 × 48 frame at four bits per phase. The [verifier](verify_420.py) measures the UTF-8 lengths of the pose and board literals, including punctuation and keys. They exclude separators between successive literals, definitions and proof terms. The tile counts are checked by Lean and the byte counts by Python.

### Three patches for each new rule

Every new rule reuses a 256-move dense prefix and appends three steps of the verifier, each for 256 moves. The [profile](Frontier420/Profile.lean) proves that 266 patches contain one tile, 34 contain two, four contain three and 14 contain four. At 301 of 318 boundaries, the number of changed tiles equalled the number of occupied tiles. The other 17 boundaries save 22 entries in total. The Python cross-check finds these savings across 16 rules. Much of the byte saving here comes from replacing explicit tree structure with tile keys.

### A longer walk with occasional full checkpoints

The [long proof](Patch/LLRRRRLRRLRLRLRR.lean) continues `LLRRRRLRRLRLRLRR` from its earlier [4,096-move checkpoint](Moving/LLRRRRLRRLRLRLRR.lean). The [frame conversion](Patch/Bridge.lean) proves that moving the old tile keys 0, 1, 2 and 3 to 4, 5, 7 and 8 preserves the entire decoded tape. This widens the frame from [−8,24)² to [−24,24)² while retaining the earlier bound on departures.

Each group of eight 256-move segments checks seven patches and then one full snapshot. This caps the chain of nested patch expressions at seven, plus the starting state. Computing the last segment of a group still requires its inherited starting board. The [profile](Frontier420/Long.lean) counts 160 changed values in 42 patches and 52 occupied values in six full snapshots. A full sparse snapshot every time would supply 396 occupied values. The continuation alone saves 44.8% of the literal bytes. The exact state at 16,384 has position (−4,−8) and heading north. The proposed entrance at 102,375,435 still requires another 102,359,051 moves and the endpoint checks.

## Isolated comparisons from blank

Each timed Lean module checks the entire walk from blank, including the initial 4,096 moves. This keeps the methods comparable. The retained proof above imports an earlier proof. All timed methods use the same 48 × 48 frame, four-bit phase digits, initial pose, rule, 256-move boundaries and common verifier import.

* **Dense** gives the complete rectangular board at each boundary.
* **Moving** gives a complete tiled snapshot at each boundary.
* **Anchored** gives a full moving snapshot every eighth time and a patch otherwise.

The table reports three trials as median (minimum–maximum) in seconds. Peak MiB shows median per-process peak resident memory for compilation and replay, respectively. The baseline uses a trivial proof with the same import. The byte columns cover the checkpoint literals, the whole generated Lean file and the whole compiled `.olean` file.

| Moves | Format | Literal B | Source B | Compiled B | Compile s | Replay s | Peak MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | baseline | 0 | 102 | 3,024 | 0.35 (0.28–0.43) | 3.07 (2.34–3.98) | 239.3 / 197.3 |
| 4,096 | dense | 24,472 | 27,364 | 156,464 | 3.22 (2.33–5.73) | 5.83 (5.04–8.99) | 277.7 / 236.4 |
| 4,096 | moving | 7,404 | 10,324 | 243,816 | 3.79 (2.94–5.21) | 7.00 (5.23–10.71) | 307.1 / 243.4 |
| 4,096 | anchored | 6,229 | 10,135 | 265,656 | 4.85 (4.36–8.96) | 8.79 (6.88–11.34) | 290.1 / 271.9 |
| 8,192 | dense | 51,659 | 56,999 | 256,552 | 7.21 (5.83–8.73) | 10.14 (8.61–13.35) | 283.0 / 242.6 |
| 8,192 | moving | 29,321 | 34,705 | 498,808 | 7.95 (7.01–9.62) | 10.75 (8.60–12.95) | 283.4 / 277.7 |
| 8,192 | anchored | 18,567 | 25,931 | 533,208 | 12.31 (10.79–15.85) | 17.82 (12.18–18.32) | 301.7 / 279.9 |
| 16,384 | dense | 112,382 | 122,744 | 465,512 | 20.20 (14.61–28.03) | 22.24 (14.75–22.78) | 277.6 / 243.3 |
| 16,384 | moving | 91,358 | 101,796 | 1,045,336 | 18.62 (14.58–25.45) | 25.65 (13.15–25.97) | 307.0 / 277.7 |
| 16,384 | anchored | 52,568 | 67,037 | 1,143,152 | 28.13 (27.63–41.94) | 32.91 (23.18–56.01) | 311.6 / 279.9 |

### Exploratory trial using only patches

The trial below checks every 256-move boundary with a relative checkpoint, so that each new snapshot depends on the preceding chain. At 16,384 moves that is 64 consecutive patches. We added periodic full checkpoints after seeing the 8,192-move timings, while the longer trial was still in progress. The following measurements are **single observations**.

| Moves | Format | Literal B | Source B | Compiled B | Compile s | Replay s | Peak MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4,096 | patch | 5,986 | 10,034 | 259,896 | 5.77 | 8.87 | 291.1 / 247.5 |
| 8,192 | patch | 16,261 | 23,909 | 521,168 | 30.19 | 39.27 | 311.2 / 247.5 |
| 16,384 | patch | 45,631 | 60,679 | 1,122,800 | 390.13 | 409.93 | 319.8 / 282.4 |

Checking all 64 endpoints with patches alone reduced the literals to 45,631 bytes. This one run took 390.13 seconds to compile and 409.93 seconds to replay. The increasing time is consistent with repeatedly evaluating earlier patch expressions. We have no direct count of reductions or formal complexity result for Lean's evaluation strategy. Eight is a tested spacing. We have not optimized it. These measurements give no reliable cost estimate for a hundred-million-move entrance.

## Measurement conditions

The runs used Lean 4.37.1 on a shared Apple M2 with 16 GB and two Lean threads on 29 December 2026. Other builds ran concurrently. The exploratory run and the first anchored comparison overlapped. The following two trials rotated the order of the three repeated formats. Small differences can be swamped by background load.

[Compilation](benchmark_sparse.py) includes startup, elaboration, kernel checks and writing the module. Replay checks the isolated `Control` module against prebuilt dependencies. It includes startup and module discovery. It excludes source generation, the classification study and the separate fresh replay of the full proof closure. No baseline time was subtracted.

## Reproduction

From the study directory, the first command below checks the recorded [raw trials](patch-benchmark.csv) for the method order, all counts, source and literal lengths, frame and compiled-size consistency. The remaining commands generate new measurements with [the isolated benchmark](benchmark_patch.py) on macOS or Linux. The pure patch run may take several minutes.

```sh
export LEAN_NUM_THREADS=2
python3 -B report_patch.py
python3 -B benchmark_patch.py --methods dense moving patch > exploratory.csv
python3 -B benchmark_patch.py --methods anchored --no-baseline > anchored.csv
python3 -B benchmark_patch.py --start-trial 2 --repeats 2 > repeated.csv
```

Run `python3 -B verify_patch.py --fresh` for the proofs and adversarial tests, and `python3 -B verify_420.py --fresh` for the entire frontier study through lag 420. No proof requires a benchmark time.
