# A longer test with duplicate direct controls

[Six-word comparison](FREQUENT.md) · [Lean proof](Frontier1124/Long.lean) · [Driver](benchmark_long.py) · [18 measurements](long-benchmark.csv)

**Keep direct replay as the default for this word.** With the longer horizon, restricted reuse increased compiled size by 6.34%. The median difference in compilation time was about the size of the gap between two identical direct runs. The small apparent replay advantage also falls within that variation.

## What changed

For `LLLLLRLLLLRRRLRR` (lag 1,112), extending the horizon to 16,384 brings a second local source above the cutoff of 16 uses. The blocks at 272 and 464 supply 40 and 28 translated uses. Their 1,088 moves cover 6.75% of the timed segment.

All three standalone modules check moves 256 to 16,384 in 63 intervals of 256 moves. The driver checks the 64 shared states against [the direct study](Frontier1124/Moves02.lean) and matches both local source certificates and all 63 plans to [the restricted study](Frontier1124/Long.lean). It uses the same 96 × 96 frame. Timings include source proofs and exclude generation, opening and observational audit.

## Within-round comparison

A and B compile identical direct source text in fresh processes. R is the restricted method. After one warm-up per method, the driver runs all six permutations once in a fixed shuffled order. For each operation and round, the reference time is the mean of A and B. The control gap is the absolute difference of A and B divided by that mean. This describes variation within the run. It gives no confidence interval.

| Operation | Median R / reference | Median control gap | R faster than reference | R faster than both controls |
| --- | ---: | ---: | ---: | ---: |
| Compile | 1.0205 | 2.03% | 1 of 6 | 0 of 6 |
| Replay | 0.9931 | 1.79% | 4 of 6 | 3 of 6 |

Times in seconds follow the labels regardless of execution order.

| Round | Order | Compile A | Compile B | Compile R | Replay A | Replay B | Replay R |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | ARB | 4.582 | 4.466 | 4.621 | 4.848 | 4.931 | 5.028 |
| 2 | RAB | 4.579 | 4.689 | 4.730 | 4.988 | 5.083 | 4.954 |
| 3 | BAR | 4.712 | 4.633 | 4.676 | 5.236 | 5.080 | 5.237 |
| 4 | ABR | 4.669 | 4.743 | 4.801 | 5.106 | 5.247 | 5.130 |
| 5 | BRA | 4.716 | 4.753 | 4.912 | 5.257 | 5.263 | 5.234 |
| 6 | RBA | 4.956 | 4.779 | 4.866 | 5.313 | 5.344 | 5.281 |

Compilation includes kernel checking. Each separate replay checks the new module against built imports. The direct proofs each occupied 71,513 source bytes and 1,305,280 compiled bytes. Restricted proofs occupied 76,446 and 1,388,048 respectively. The shared M5 Pro ran Lean 4.37.1 with two Lean threads. The one-minute load average ranged from 5.29 to 5.82 at the sampled run boundaries.

From `studies/atlas-cohort` use `python3 -B benchmark_long.py` to check the saved measurements and regenerate the table inputs. To repeat on macOS or Linux with Python 3.10 or later, use a fresh output file.

```sh
python3 -B benchmark_long.py --run > /tmp/long-1124.csv
python3 -B benchmark_long.py --input /tmp/long-1124.csv
```
