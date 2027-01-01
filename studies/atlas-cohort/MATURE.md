# How much does replay cost on a mature board?

[Measurements](mature-timings.csv) · [Runner](time_mature.py) · [Summary](summarize_mature.py) · [25-way example](Peak25.lean) · [260 losses](LOSS260.md)

The largest board benefits from wider checkpoint spacing even when verification is included. At a spacing of 2,048, the median for **16,384 moves** is 64.41 seconds including an independent LeanChecker replay. At 512, it is 119.14 seconds. The smaller board shows little difference between 1,024 and 2,048.

## Design

Use the last 16,384 moves before each proposed entrance, with every nonzero cell on the proposed starting board. The two cases have 181,306 and 875,841 nonzero cells at the end. Each source checks every intermediate segment and joins them. Repeated tile values share a declaration within the source. Each spacing on a given board starts and ends with identical snapshots.

* Generate the six inputs once. At each spacing build a fresh Lean process with one thread and write the compiled module. In a separate process use `LeanChecker.replayFromImports` on that module. Every build and replay succeeded. The two commands run sequentially.
* Take three paired measurements per board and spacing. Rotate the order of spacings each round and reverse the order of boards for the middle round. Record input hashes, elapsed time, process CPU time and maximum resident memory. The table uses medians of **paired totals** and the largest memory figure in any one process.
* Measurements used Lean 4.37.1 on the M2 MacBook Air, at low priority with other proof work running. Load varied markedly. Differences of a second on the smaller board give little reason to prefer one spacing over another.

| Walk | Spacing | Source bytes | Elapsed range (s) | Median (s) | CPU (s) | Moves/s | Peak MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 260 losses | 512 | 985,563 | 34.65–41.80 | 39.76 | 38.51 | 412.1 | 1,085 |
| 260 losses | 1,024 | 625,863 | 33.48–36.37 | 35.42 | 34.99 | 462.6 | 1,148 |
| 260 losses | 2,048 | 444,007 | 34.43–38.17 | 36.54 | 35.43 | 448.4 | 1,273 |
| 25-way peak | 512 | 5,000,609 | 112.05–120.83 | 119.14 | 117.15 | 137.5 | 2,114 |
| 25-way peak | 1,024 | 3,095,846 | 71.59–85.78 | 83.75 | 82.01 | 195.6 | 1,575 |
| 25-way peak | 2,048 | 2,142,265 | 55.77–64.67 | 64.41 | 63.04 | 254.4 | 1,441 |

The timing excludes generating snapshots, building common dependencies, transferring files, checking adjacent block interfaces, and proving the final entrance predicates. A late segment with a supplied starting board proves no new prefix from blank.

## Scheduling implication

Charging all 81,813,319 moves of the 25-way case at the late 2,048 rate gives **87.4 CPU-hours**, versus 162.5 at 512. Doing the analogous calculation for 42,917,485 moves and spacing 1,024 gives **25.5 CPU-hours**. These are scale estimates. Earlier boards can be cheaper, joins incur further costs, and multiple workers share memory bandwidth. Neither estimate predicts completion time.

Before attempting the entire 25-way replay, test a linked run of 64 blocks at spacing 2,048, including all cross-block joins. Compare with a smaller run for the 260-loss walk at spacing 1,024. Keep the independent period-172 control separate and stagger verification to avoid paging.

## Reproduction

From the study directory on macOS or Linux with Lean and Python 3.10 or later, choose a fresh filename.

```sh
export LEAN_NUM_THREADS=1
lake build Peak25.Data Lost260.Data
lake env python3 -B time_mature.py /tmp/new-mature.csv --rounds 3
python3 -B summarize_mature.py /tmp/new-mature.csv
python3 -B summarize_mature.py
```

The final command summarizes the recorded run. The one-spacing [earlier benchmark](benchmark_peak25.py) measures elaboration without replay and remains available separately.
