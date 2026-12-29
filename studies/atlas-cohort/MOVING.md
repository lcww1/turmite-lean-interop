# When does a moving tile help?

[Follow-up on changed tiles](PATCH.md) · [Lean API](../../docs/MovingReplay.md) · [Classification study](FRONTIER320.md) · [Review](REVIEW320.md) · [Research priorities](PROGRESS.md)

**For a tiled proof, use the moving verifier when consecutive departures tend to stay together.** It accepts the existing sparse checkpoints unchanged. In the LR experiment the median time for replaying a module fell from 20.09 seconds to 10.48 seconds. Dense replay took 9.62 seconds. The ranges for dense and moving overlap. Dense remains the simpler default on a compact board.

## What changed

[MovingReplay](../../TurmiteInterop/MovingReplay.lean) keeps the most recently used 16 × 16 tile active. It saves that tile on a change or at a successful endpoint. Previously visited tiles remain available on return. The outer frame stays fixed, including checks at partial edge tiles.

The proof of `run_eq` covers every frame, word, starting snapshot and length. It gives equality of the optional results from the moving and sparse procedures, including exact tree equality on success and agreement on rejection. A starting trie need not be pruned. An arbitrary start need not be reachable from blank. The `certify` theorem supplies the same segment proof for reuse in other arguments.

[Adversarial checks](Moving.lean) exercise a four-tile return, clearing an earlier mark, stale values, altered pose, wrong length, overflow and stepping past a boundary. The [mixed-prefix proof](Moving/LLRRRRLRRLRLRLRR.lean) reuses an earlier dense proof through move 256, then appends fifteen moving segments of 256 moves each. At 4,096 the ant is at (−2,−6) heading south. The proposed entrance at move 102,375,435 still requires 102,371,339 moves and the endpoint checks.

| Complete control | Blank moves | Segments | Lag | Classification |
| --- | ---: | ---: | ---: | --- |
| [LR](Moving/LR.lean) | 9,977 | 39 | 104 | Rigid |
| [LLLLLLRRLRL](Moving/LLLLLLRRLRL.lean) | 177 | 3 | 148 | Flexible |

These proofs reuse the sparse checkpoint literals and panel readings. Each derives the entrance via the moving proof of the entire blank walk. The comparison with the dense endpoint concerns the whole infinite state. Rechecking the [two existing examples](SHORT.md#provenance) adds no new blank classifications.

## What actually crossed a tile boundary?

Lean proves the [profile of all 135 new extensions](Frontier320/Profile.lean) in the frame [−24,24)². Each starts with an empty cache at time 256. We count departures at times 256 through 511, corresponding to moves 257 through 512. The final arrival is excluded. The [logical counter](../../TurmiteInterop/MovingProfile.lean) records a new run when the next departure lies in a different tile. A return to a previous tile starts another run.

* **128 of 135** segments stay in one tile. A single 16 × 16 tile suffices for their departures.
* **Seven** segments change tiles, with 4, 12, 12, 13, 14, 14 and 16 changes respectively.
* Across 34,560 departures there are **220 runs**, comprising 135 initial loads and 85 changes.

The theorem `measured_eq` uses successful segment checks to rule out a failed count. Theorem `profile` ties each count to the actual blank path via the dense prefix. `loads_total` proves the totals. [ProfileExport](ProfileExport.lean) exports the counts by spelling, and the verifier compares them to the departure coordinates. These numbers depend on alignment and segment boundaries. They describe the sequence of tiles. We have no corresponding measures of physical memory transactions, evaluation sharing or exact kernel work.

## Measurements on actual extension steps

We timed isolated modules containing the 135 segments from clocks 256 to 512. They start with the supplied complete nonblank states and exclude the separate proofs of the first 256 moves. Every method used four bits per phase on the same 48 × 48 frame. The experiment limits the comparison to segment checking. No Atlas classification proof enters the timed module.

Most walks in this benchmark stay on one tile. The next table isolates the seven that change tiles. Each table reports **seconds as median (minimum–maximum)** over three trials. The final column gives median peak resident memory in MiB for compilation and replay respectively. Literal and compiled sizes are bytes.

### All 135 extensions

| Moves or rows | Method | Literal B | Compiled B | Compile s | Replay s | Peak MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | baseline | 0 | 3,024 | 0.34 (0.32–0.34) | 3.80 (3.32–3.95) | 238.5 / 197.3 |
| 135 | dense | 373,278 | 2,677,992 | 25.68 (18.61–31.76) | 29.35 (20.11–39.77) | 372.6 / 236.7 |
| 135 | sparse | 77,097 | 3,339,344 | 71.81 (63.83–99.73) | 71.15 (55.99–93.67) | 413.2 / 279.7 |
| 135 | moving | 77,097 | 3,339,344 | 30.25 (27.16–32.84) | 27.66 (25.33–55.02) | 376.1 / 272.9 |

Median replay time fell from 71.15 seconds with the direct sparse verifier to 27.66 seconds with the moving verifier. Dense replay took 29.35 seconds. The observed ranges for dense and moving overlap substantially.

### Seven extensions with tile changes

| Moves or rows | Method | Literal B | Compiled B | Compile s | Replay s | Peak MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | baseline | 0 | 3,024 | 0.36 (0.32–0.43) | 3.55 (3.29–4.20) | 239.2 / 197.3 |
| 7 | dense | 20,852 | 211,760 | 1.56 (1.51–2.70) | 5.02 (4.00–5.25) | 271.9 / 236.3 |
| 7 | sparse | 5,567 | 271,216 | 5.19 (4.61–8.85) | 9.04 (7.41–13.61) | 314.3 / 279.5 |
| 7 | moving | 5,567 | 271,216 | 2.41 (2.19–2.88) | 4.99 (4.17–5.83) | 281.5 / 241.6 |

Moving and sparse use identical literals. Their compiled sizes agree in these trials. On the full batch, those literals use about 79% fewer bytes than the dense inputs, while the tiled compiled module is about 25% larger. Dense versus moving changes both storage and verification. The comparison of sparse and moving isolates the verifier change. The seven-case timings give no reliable separation between dense and moving.

## Controls and growing prefixes

The first two tests use the original frames, 8 × 8 with four bits per phase for LLLLLLRRLRL and 49 × 45 with one bit for LR. The 512, 2,048 and 4,096 tests use `LLRRRRLRRLRLRLRR` in the asymmetric square [−8,24)² with four bits per phase. For these measurements each module starts from blank. The retained study proof separately demonstrates reuse of the 256-step checkpoint.

| Moves or rows | Method | Literal B | Compiled B | Compile s | Replay s | Peak MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | baseline | 0 | 3,024 | 0.34 (0.28–0.37) | 2.79 (2.75–3.18) | 238.7 / 197.2 |
| 177 | dense | 174 | 56,904 | 0.49 (0.36–0.50) | 2.91 (2.55–3.10) | 256.4 / 204.2 |
| 177 | sparse | 336 | 61,280 | 0.57 (0.49–0.61) | 3.24 (2.85–3.39) | 257.6 / 207.0 |
| 177 | moving | 336 | 61,280 | 0.51 (0.49–0.53) | 3.07 (2.81–3.36) | 260.3 / 205.0 |
| 9977 | dense | 19,344 | 281,464 | 7.05 (6.89–7.06) | 9.62 (9.29–10.98) | 281.8 / 235.6 |
| 9977 | sparse | 22,682 | 674,552 | 20.17 (18.65–21.98) | 20.09 (18.52–25.30) | 327.4 / 303.4 |
| 9977 | moving | 22,682 | 674,552 | 7.92 (6.80–9.93) | 10.48 (7.88–12.93) | 290.7 / 243.0 |
| 512 | dense | 771 | 58,064 | 0.66 (0.46–0.75) | 2.80 (2.52–3.32) | 273.0 / 237.4 |
| 512 | sparse | 463 | 61,152 | 0.81 (0.56–1.05) | 2.89 (2.52–3.77) | 281.2 / 247.5 |
| 512 | moving | 463 | 61,152 | 0.86 (0.70–0.98) | 3.16 (2.89–3.46) | 276.9 / 241.1 |
| 2048 | dense | 3,680 | 99,168 | 1.76 (1.56–2.04) | 4.33 (3.91–4.97) | 279.0 / 235.2 |
| 2048 | sparse | 2,160 | 108,464 | 2.73 (2.31–4.69) | 4.83 (4.69–5.82) | 280.7 / 247.8 |
| 2048 | moving | 2,160 | 108,464 | 2.04 (1.62–2.63) | 4.06 (4.00–5.94) | 279.2 / 234.2 |
| 4096 | dense | 8,152 | 147,416 | 3.28 (2.82–4.25) | 5.74 (4.90–7.15) | 277.3 / 239.7 |
| 4096 | sparse | 6,568 | 193,160 | 5.18 (5.02–6.83) | 14.43 (7.20–16.62) | 301.2 / 278.9 |
| 4096 | moving | 6,568 | 193,160 | 3.85 (3.74–6.61) | 6.21 (5.54–9.62) | 280.2 / 241.1 |

The 4,096-move observations favour moving over direct sparse replay on median time, with substantial run-to-run variation. The shorter measurements include a large fixed cost. None of these timings establishes the cost of a hundred-million-step entrance.

## Conditions and reproduction

An Apple M2 with 16 GB of memory, Lean 4.37.1 and two Lean threads ran the trials on 29 December 2026. Other builds ran concurrently. Each benchmark rotates the method order over three trials. All control modules import the same library. Each trial also includes a trivial proof. Small timing differences around startup cost should be treated as noise. The tables show raw times because subtracting the baseline can produce negative values.

Compiler time includes startup, imports, elaboration, kernel checks and writing the module. Replay time includes startup and module search and checks only the new `Control` module against the prebuilt library. It excludes generation of source, earlier prefix proofs for the 135 extensions, the Atlas bridge and the final classification. Compiled bytes count the entire `.olean` file, including definitions and metadata. Per-process peak RSS uses `wait4` with macOS and Linux unit conversion. The fresh verifier commands separately replay the full required import closures.

From this directory with Python 3.10 or newer on macOS or Linux, run

```sh
export LEAN_NUM_THREADS=2
python3 -B verify_moving.py --fresh
python3 -B verify_320.py --fresh
python3 -B benchmark_moving.py --repeats 3 > controls.csv
python3 -B benchmark_320.py --repeats 3 > extensions.csv
python3 -B benchmark_320.py --crossings-only --repeats 3 > crossings.csv
python3 -B report_moving.py
```

The last command checks trial order, source sizes, trial counts and compiled-size consistency and prints the tables from the recorded [control](moving-benchmark.csv), [full-batch](moving-batch.csv) and [crossing](moving-crossings.csv) files. Benchmark times are exploratory and carry no pass threshold. See [the implementation](benchmark_moving.py) and [the separate batch experiment](benchmark_320.py) for the exact modules timed.
