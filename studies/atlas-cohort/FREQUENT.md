# Do frequently reused sources pay for themselves?

[Earlier pilot](INTERVALS.md#frequent-sources) · [Benchmark code](benchmark_frequent.py) · [72 measurements](frequent-benchmark.csv) · [Progress](PROGRESS.md)

**Direct replay was usually faster through move 8,192.** Only six of 770 words qualified. All 11 qualifying sources made four left-turn circuits of a unit square. On these cases, restricted reuse took a median 3.5% longer to compile and 2.6% longer to replay. Its compiled modules occupied 12.9% more space. These measurements support keeping direct replay as the default at this horizon. They tell us little about more varied local computations.

## Which sources qualify?

We fixed the pilot cutoff of **at least 16 translated uses per source** before screening. We examined all 770 frontier spellings through positional lag 1,124 at a common horizon. For each spelling, the search starts at move 256, uses disjoint 16-move blocks and stops at 8,192. Its key consists of the incoming heading and the 16 turns. The earliest aligned instance of each key supplies the source. Later instances at nonzero displacements count as uses.

| Lag | Rule | Source starts | Uses per source | Moves reused |
| ---: | --- | --- | --- | ---: |
| 472 | `LLLLLRLLLLRRLRLR` | 384, 416 | 17, 21 | 608 |
| 524 | `LLRRLLLLLLRLLLLL` | 288, 400 | 21, 18 | 624 |
| 588 | `LLLLLLRLLLLLRLLL` | 256, 576 | 31, 29 | 960 |
| 716 | `LLLLLLLRRLLLLRLL` | 352, 448 | 16, 16 | 512 |
| 872 | `LLLLLLLLLLLLRLRR` | 336, 704 | 58, 56 | 1,824 |
| 1,112 | `LLLLLRLLLLRRRLRR` | 272 | 16 | 256 |
| **Six spellings** | | **11 sources** | **299 uses** | **4,784** |

Only one of the 35 new words qualifies. All six eligible spellings were timed. The pilot word at lag 872 accounts for 114 of the 299 uses. The median ratios below give each spelling equal weight.

## What the proofs establish

[Sample proofs](Frontier1124/Samples.lean) start from blank. The theorem `sample_profiles` checks each row's source starts and use counts in literal spelling order, together with alignment for the six plans and the longer plan below. The theorem `sample_counts` checks six distinct rules, 11 sources, 299 translated uses and four sites per use. In **292 uses** at least one read phase differs from the corresponding source phase. In **126** every phase differs. Across 4,784 paired departures there are **3,724 unequal phases**. Both phases always select a left turn. See [`separated`](Frontier1124/Verified.lean) for the pointwise conclusion.

For any cutoff, [`Frequency.Certified`](Frontier1124/Frequency.lean) requires a checked opening and a chain of checked plans. Each logged use identifies the actual source instruction and its translated target in that chain. The proof relates the 17 poses and 16 turns on the blank trajectory. Target times are exact, ordered and nonoverlapping. Registered sources and used sources agree in both directions. The cutoff counts translated targets alone. A [negative test](Frontier1124/Samples.lean) rejects cutoff 29 on the longer plan because its second source has 28 uses.

The [screen](benchmark_frequent.py) selects the earliest aligned sources and computes which rules qualify. Its completeness, the mapping to the pinned catalogue and the timings are external to Lean. The [witness generator](generate_frequency.py) takes the same source and snapshot literals and checks equality of the action lists for every timed interval. The audit modules add separate proofs and are excluded from the timings. An [independent walk](verify_876.py) rotates a direction vector and counts visits before reducing them to phases. The [verifier](verify_1124.py) rescreens all 770 words, including the 764 negatives, and compares the ordered 299 uses, shifts, footprints and phase counts with the Lean export.

## One word at two horizons

For `LLLLLRLLLLRRRLRR` (lag 1,112), a source at move 272 has 16 translated uses through 8,192. Searching through 16,384 yields 40 uses for that source and 28 for the source at 464. Selection is offline. Passing the threshold later can cause earlier uses to appear in the longer plan. The two sets overlap.

Lean verifies all **68 uses** across 39 checkpoint intervals. In 52 uses at least one phase changes, and in nine all 16 change. There are 536 differing phases. For example, moving from source 464 to target 1,552 shifts the path by (−2, −10) with every read phase different. These are finite statements about one blank walk. The [prepared classification](FRONTIER1124.md) concerns infinite sequences.

[Both proofs](Frontier1124/Verified.lean) reach the same full state at 16,384. The direct continuation and the [alternative plan](Frontier1124/Long.lean) each account for the same prefix. Among the new 35 words the [numerical search and count checks](tracker.py#L107-L124) found 1,847 sources and 3,307 translated targets before filtering by frequency. Only the two sources above met the cutoff. The [tracker](PROGRESS.md) allows inspection at other cutoffs. Changing the cutoff there only changes the numerical search summary.

A [longer benchmark with two identical direct controls](LONGTIMING.md) timed the lag-1,112 continuation through move 16,384. The 0.69% median advantage in separate replay was smaller than the 1.79% median gap between those controls. Compilation took a median 2.05% longer and compiled bytes increased 6.34%.

## Matched proofs

For each rule both modules prove the same `SparseReplay.Segment` over 7,936 moves. They use identical imports, frame, spelling and 32 complete states, with 31 intervals of 256 moves each. The [generator](benchmark_interval.py) reads back every emitted checkpoint and the driver compares those states and the final theorem. The direct method uses `MovingReplay`. The restricted method includes local source proofs and uses [`IntervalReplay`](../../docs/IntervalReplay.md) for the selected sources, translated targets and intervening direct moves. Both methods check the full destination.

Each round covers 47,616 moves per method, with 4,784 moves at translated targets in the restricted variant. Timing excludes the opening, search, generation, import builds and observational audit. The separate blank proofs extend lags 472 and 524 from 2,048 to 8,192, and lags 588 and 716 from 4,096 to 8,192. This contributes 20,480 additional moves to the [schedule](Frontier1124/Schedule.lean). Lag 872 was already at 8,192 and lag 1,112 has a longer proof.

## Measurements

Each of six rounds times one consecutive pair per spelling. The driver uses a fixed SHA-256 shuffle of word order and method assignments. Each method comes first for three words per round and three repetitions per word. Both methods were warmed up on the pilot before measurement. Every timed job uses a fresh directory and compiler process, then a fresh `leanchecker` process on that module against its built imports. Compilation already includes kernel checking. Reported times include process startup.

| Operation | Direct total | Restricted total | Median restricted / direct | Pairs favouring direct |
| --- | ---: | ---: | ---: | ---: |
| Compilation | 91.802 s | 94.787 s | 1.0351 | 33 / 36 |
| Separate kernel replay | 115.322 s | 117.586 s | 1.0261 | 26 / 36 |

The totals sum all six rounds. Each ratio compares the two runs for one spelling in the same round. The median is taken over those 36 ratios. It exceeds one in both order groups for both operations. Excluding the earlier pilot, the respective medians remain 1.0321 and 1.0226.

| Lag | Median compile ratio | Median replay ratio | Direct compiled bytes | Restricted compiled bytes |
| ---: | ---: | ---: | ---: | ---: |
| 472 | 1.0225 | 1.0178 | 639,096 | 712,512 |
| 524 | 1.0303 | 1.0095 | 558,472 | 632,848 |
| 588 | 1.0495 | 1.0086 | 497,608 | 572,232 |
| 716 | 1.0351 | 1.0302 | 453,112 | 525,328 |
| 872 | 1.0699 | 1.0420 | 442,688 | 519,336 |
| 1,112 | 1.0373 | 1.0312 | 608,120 | 650,032 |

Counting each distinct module once, the six direct proofs use 161,200 source bytes and 3,199,096 compiled bytes. Restricted proofs use 181,293 and 3,612,288 respectively. Byte counts were stable across repetitions. Both lag-872 source hashes match their [pilot counterparts](interval-frequent.csv).

The machine was an Apple M5 Pro with 18 CPU cores and 48 GiB of memory, running Lean 4.37.1, two Lean threads and Python 3.13.12. The one-minute load average sampled at each job’s start and end ranged from 3.97 to 5.17 with median 4.31. The machine was shared. The 36 pairs have no direct-versus-direct control. Small differences can include machine variation. The observations measure repeatability on these six words. A larger number of repetitions does not broaden the set of trajectories.

Memory use depended on the word. During separate replay, the median peak resident memory fell from 281.4 to 250.4 MiB at lag 524 and from 281.2 to 251.0 MiB at lag 872. The other four medians changed by less than 4 MiB. During compilation both increases and decreases occurred. The CSV reports bytes per process.

## Reproduction

From `studies/atlas-cohort` run

```sh
python3 -B benchmark_frequent.py
lake build Frontier1124.Verified
lake env lean --run Hits1124Export.lean --sample > /tmp/turmite-sample-hits.csv
```

The driver regenerates the roster, all timed sources and the balanced order. It checks hashes, byte counts, repeated compiled sizes and run metadata. Wall times and load averages remain empirical. To remeasure on macOS or Linux with the pinned toolchain and Python 3.10 or later, choose a new output path and run

```sh
python3 -B benchmark_frequent.py --run > /tmp/turmite-frequent.csv
python3 -B benchmark_frequent.py --input /tmp/turmite-frequent.csv
```
