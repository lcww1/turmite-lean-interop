# Does the checkpoint recommendation survive a change of rule?

[Raw measurements](cross-benchmark.csv) · [Driver](benchmark_cross.py) · [Lean verification](verify_cross.py) · [Earlier single-rule experiment](SPACING.md) · [Progress](PROGRESS.md)

**Keep 256 moves for throughput and 512 for a smaller proof with a modest time cost.** On three blank walks, changing the spacing from 256 to 512 reduced compiled size by 39.48% to 42.05%. Across the three walks, median increases ranged from 3.70% to 5.33% for compilation and 4.95% to 5.73% for separate kernel replay. The direction was consistent for compilation. Variation between identical controls limits the precision of these estimates. The earlier [long-control segment](SPACING.md) showed the same direction of change, with a smaller compilation penalty.

## Which walks were tested?

Rank the [31 additions through lag 1,296](FRONTIER1296.md) by the number of **distinct departure sites in their first 16,384 moves from blank**. The three selected ranks are the minimum, median and maximum. There are no ties. Every departure writes one cell. A site can return to phase zero, so counting nonzero phases at the endpoint would answer a different question.

| Rank | Spelling | Sites | Tiles visited | Changes of tile | Existing proof |
| ---: | --- | ---: | ---: | ---: | --- |
| 1 | `LLLLLLLLLRLLLLRR` | 509 | 8 | 1,066 | [Moves01](Frontier1296/Moves01.lean) |
| 16 | `LRLRLRLRRLRL` | 1,496 | 9 | 1,105 | [Moves14](Frontier1296/Moves14.lean) |
| 31 | `LRLRLRLRRLRRRRRL` | 2,309 | 20 | 1,033 | [Moves29](Frontier1296/Moves29.lean) |

The three walks differ substantially in the area written but have similar numbers of changes between consecutive departure tiles. The frame for all three is [−56, 72) × [−56, 56), with 16 × 16 tiles and four bits per phase. The middle spelling has length 12. The other two have length 16. The comparison covers this frame, horizon, selection and machine. A broader sample would be needed to generalise to other workloads.

## Timing and compiled size

Each entry below is the median of four rounds for one spelling. The reference in each round is the mean of two byte-identical runs at spacing 256. The peak resident memory figures are per process.

| Rank | Spacing | Compiled bytes | Compile s | Replay s | Compile MiB | Replay MiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 256 | 1,109,920 | 5.369 | 5.835 | 313.6 | 248.6 |
| 1 | 512 | 643,208 | 5.547 | 6.124 | 348.4 | 283.0 |
| 1 | 1,024 | 378,832 | 6.130 | 6.754 | 398.2 | 344.3 |
| 16 | 256 | 1,415,128 | 5.325 | 5.830 | 313.7 | 248.2 |
| 16 | 512 | 831,744 | 5.617 | 6.186 | 352.3 | 304.4 |
| 16 | 1,024 | 513,360 | 6.187 | 6.732 | 396.3 | 344.1 |
| 31 | 256 | 1,386,672 | 5.256 | 5.764 | 314.9 | 279.1 |
| 31 | 512 | 839,184 | 5.457 | 6.049 | 347.2 | 303.4 |
| 31 | 1,024 | 542,936 | 5.884 | 6.551 | 443.5 | 376.2 |

The changes below compare each run with its own round’s reference before taking medians. Dividing the median times above can give different percentages.

| Rank | Spacing | Compiled change | Compile change | Replay change | Compile memory | Replay memory |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 512 | −42.05% | +3.70% | +4.95% | +10.92% | +13.85% |
| 1 | 1,024 | −65.87% | +14.64% | +16.89% | +26.98% | +38.52% |
| 16 | 512 | −41.22% | +5.33% | +5.73% | +12.27% | +22.66% |
| 16 | 1,024 | −63.72% | +14.83% | +15.98% | +26.32% | +38.65% |
| 31 | 512 | −39.48% | +4.25% | +5.69% | +10.25% | +8.71% |
| 31 | 1,024 | −60.85% | +12.12% | +14.05% | +40.87% | +34.80% |

Spacing 512 took longer to compile in all 12 comparisons, and longer to replay in 11 of 12. The median increases across the 12 comparisons were 4.41% and 5.25%, respectively. The corresponding median peak memory increases were 10.33% for compilation and 13.85% for replay. Moving to 1,024 saved 60.85% to 65.87% of compiled bytes, with median time increases of 14.49% and 15.86%. The 1,024 spacing trades storage for time and memory. Its median peak compile memory rose by as much as 40.87% for the largest footprint.

The absolute difference between the two 256 runs divided by their mean gives a check on timing variation. Median gaps per spelling ranged from 0.43% to 3.09% for compilation and 1.51% to 2.22% for replay. Individual gaps reached 8.64% and 9.32%, respectively. The pooled medians describe these 12 observations. There are four repetitions on each of three walks. The two memory columns report changes in peak resident memory per process.

## What changes when an intermediate checkpoint is removed?

Consider adjacent departures just before and after a checkpoint. An uninterrupted replay keeps one tile active. Restarting incurs one extra logical load if those two departures use the same tile. If they use different tiles, the unbroken walk would have changed tiles anyway.

[`Frontier1296.Cross`](Frontier1296/Cross.lean) proves this statement for arbitrary words in a fixed frame. In the `TurmiteInterop.MovingReplay` namespace, `blocks_split` applies directly to the mathematical trajectory, and `loads_split` relates two instrumented runs to their concatenation whenever the first succeeds. If the second fails, both sides of that equality give `none`. For an even number of equal positive intervals, `blocks_double` expresses the exact savings on doubling the spacing as the sum of the individual restart costs. `pairSavings_le` bounds the sum by the number of removed checkpoints. These theorems use the existing [agreement between block counts and tile loads](../../TurmiteInterop/MovingProfile.lean).

The [driver](benchmark_cross.py) also generates all **93** combinations of 31 spellings and three spacings. For each it counts the UTF-8 bytes of the complete proposed Lean module and the logical loads predicted from the departure sequence. Each interval starts cold. Loads are the number of distinct indices that either start an interval or change tile relative to the preceding departure. A boundary coinciding with a tile change counts once.

| Spacing | Checkpoints per spelling, including endpoints | Total source bytes | Reduction from 256 | Total logical loads | Reduction from 256 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 65 | 2,517,793 | — | 32,982 | — |
| 512 | 33 | 1,472,390 | 41.52% | 32,059 | 2.80% |
| 1,024 | 17 | 881,456 | 64.99% | 31,584 | 4.24% |

Moving from 256 to 512 removes 992 intermediate checkpoints across the 31 words. Of those, 923 save a load and 69 occur at a tile change. All 31 generated sources shrink by between 39.19% and 46.74%. The load reductions are much smaller. These counts describe logical accesses and generated text. Only the nine distinct modules for the three selected spellings were timed and compiled in this experiment. The totals for the 31 are computational. A second walk checked all 1,984 positive-time snapshots at spacing 256 and independently counted the loads by resetting the current tile at each interval.

## Measurement protocol

Each standalone module imports only [`MovingReplay`](../../TurmiteInterop/MovingReplay.lean), defines the literal word and board, shares repeated nonzero tile values internally and joins equal intervals by a balanced tree of `Segment.append` applications. The timed interval starts at move zero. The [deposited prefix proofs](Frontier1296/Walk.lean) instead reuse an initial 256-move proof. Their 32,768 moves already contain these test walks. This comparison contributes no new moves to the schedule.

The [separate verifier](verify_cross.py) recompiles all nine texts unchanged. For each it checks that `Control.replay` proves the same `Segment` from blank to the original complete snapshot at 16,384, then extends it with the original suffix to 32,768. Lean checks the word, frame, time, pose and complete board by definitional equality. These extra checks are outside the timings.

The four labels represent two byte-identical 256 controls (A and B), 512 (C) and 1,024 (D). Each word takes all four rows of a Williams design, `ABDC`, `BCAD`, `CDBA` and `DACB`, with different starting rows. Each label occupies each position once. Across the four rows for each word, each ordered pair of distinct labels occurs once in neighbouring positions within a row. The word order rotates between rounds and repeats its first order in round four.

Two untimed warm-ups on the smallest walk used 1,024 and 256. Each timed trial used a fresh directory and a new Lean compiler process followed by a new `leanchecker` process checking the module against built imports. Both timings include process startup and imports. Compilation includes its own kernel check. Generating the source, building shared dependencies and subsequent checks against the original proofs are excluded. Peak resident memory comes from `wait4` for each process.

All 48 measurements completed on a shared 18-core Apple M5 Pro with Lean 4.37.1, two Lean threads and Python 3.13.12. The sampled one-minute load average ranged from 3.811 to 6.471, with median 4.344. The M2 reproduced the report from the recorded M5 measurements and the full 93-row source and load profile. Checks rejected 35 malformed timing tables.

## Reproduction

With the pinned Lean toolchain and Python 3.10 or later, run these commands in `studies/atlas-cohort`.

```sh
python3 -B benchmark_cross.py
python3 -B benchmark_cross.py --profiles > /tmp/atlas-cross-profiles.csv
python3 -B verify_cross.py
```

The first command regenerates the timed sources and schedule, checks the saved CSV and reports medians, paired changes, ranges and control gaps. The second generates all 93 profiles. The third builds the generic Lean results and links the nine measured proofs to the longer walks. To collect new timings on macOS or Linux, choose a fresh output path.

```sh
python3 -B benchmark_cross.py --run > /tmp/atlas-cross-new.csv
python3 -B benchmark_cross.py --input /tmp/atlas-cross-new.csv
```
