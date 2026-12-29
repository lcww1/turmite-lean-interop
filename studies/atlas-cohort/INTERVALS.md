# Reusing a local proof between checkpoints

[Library example](../../docs/IntervalReplay.md) · [45 panels](FRONTIER876.md) · [Control](#the-131072-move-control) · [Checks](REVIEW876.md) · [Progress](PROGRESS.md)

**A proof of the local turns can replace part of the replay without supplying an interior board.** The 45 blank prefixes contain 1,568 translated uses of this kind. Their value for comparing positions and observations is clear. For extending a prefix alone, direct replay remains the better default in our tests.

## Two copies in one interval

Start `LLLLLLLLLLLLRLRR` on blank tape. At move 336 the ant begins four circuits of a unit square. The turns repeat twice more at translated squares before the next checkpoint.

| Start | Translation from 336 | Poses agreeing after translation | Turns agreeing | Reads different |
| ---: | --- | ---: | ---: | ---: |
| 448 | (0, 2) | 17 | 16 | 16 |
| 496 | (2, 0) | 17 | 16 | 16 |

The [proof](Frontier876/Example.lean) checks the full state at 256 and 512. In between, the source uses only four cells. The first copy lies entirely inside the interval. The second lands at 512. At every departure the two phases being compared specify a left turn, even though they are different. Requiring identical phases would reject the first copy.

There is also a [mixed example](Frontier876/Examples.lean). For `LRRRRLRRLRRLRLLR`, compare 768 with 4,736. The 16 departure sites are distinct and the turns read `LRRLLRRLLRRLLRRL`. The displacement is (−16, 0). All headings agree, including the landing, and all 16 read phases differ. Both examples are finite statements about actual walks from blank. They imply no infinite repetition. The [classification of the prepared panels](FRONTIER876.md) is a separate theorem.

## What the checker proves

[`IntervalReplay.certify`](../../TurmiteInterop/IntervalReplay.lean) turns a checked list of direct steps, local sources and translated uses into an ordinary segment. The segment includes the complete endpoint and a bound on writes. A source has a small independent proof on the cells it visits. At a translated use the checker verifies the pose and the required turns for each site's number of visits. It increments the target phases by those counts, preserving unrelated cells. Copying final phases from the source would generally give the wrong state. See [the importable example](../../docs/IntervalReplay.md) for the exact-phase variant too.

Each spelling starts with a 256-move proof. Of the 45 openings, 36 were proved directly and nine transferred from seven other spellings. Three transfers draw on earlier batches and six use this batch. [`Extended.proof`](Frontier876/Trail.lean) embeds the entire opening state in the larger frame. It then appends 31 intervals of 256 moves. There are 1,440 checkpoints across the 45 spellings, counting the opening endpoints.

[The search](generate_interval.py) starts at 256. Within each word it keys aligned 16-move blocks by incoming heading and turn string. It retains the earliest aligned occurrence for each key and skips zero displacements. The translated targets are disjoint. This policy excludes unaligned matches, openings, rotations and matches across words. It makes no optimality claim.

| Quantity | Checked count |
| --- | ---: |
| Intervals after the openings | 1,395 |
| Intervals containing a translated use | 652 |
| Distinct source occurrences | 980 |
| Translated uses | 1,568 |
| Uses with source and target in the same interval | 103 |
| Targets touching neither boundary of their interval | 1,390 |
| Departure sites, counted once per site per use | 15,335 |
| Uses with identical phases throughout | 595 |
| Uses with some phase difference | 973 |
| Uses with all 16 phases different | 106 |
| Differing reads, including repeat visits | 6,831 |

The two location counts overlap. All 45 words have a changed read and 19 have a completely different block. The local source proofs cover 15,680 moves. We count only the 25,088 moves at translated targets as local reuse. The nine opening transfers cover another 2,304. Together these cover 27,392 of 368,640 moves (7.43%). Checking local sources and their applications takes work. This percentage measures proof coverage.

* [`Trail`](Frontier876/Trail.lean) indexes the accepted operations by counts and durations. [`reuse_counts`](Frontier876/Reuse.lean) sums these on the exact rows.
* [`Observe`](Frontier876/Observe.lean) and [`Link`](Frontier876/Link.lean) relate operations to the earlier and later instants on the blank walk. [`Reads`](Frontier876/Reads.lean) proves the counts by summing over distinct departure cells. Repeated visits to a cell advance both phases together, preserving inequality. A duplicate site in the visit table could double-count its visits, so the audit rejects duplicates. Only intervals with targets need this extra pass.
* [`indexed_logs`](Frontier876/Verified.lean) shows that every log has 31 [accepted plans](Frontier876/Index.lean) between its track endpoints. Those plans witness the same source, hit, duration and active-interval counts as the track. [`Checked.trail`](Frontier876/Index.lean) recovers the corresponding trail proof. The ordered hit times match the log exactly. Each entry identifies an earlier source and a translated use of the same indexed certificate. Every source time appears in the log and conversely. [`distinct_sources`](Frontier876/Verified.lean) counts the 980 distinct source times after deduplication within each spelling. The generated proofs use the same named checks as the tracks. Other valid plans may exist.
* [`Audit`](Frontier876/Audit.lean) checks alignment with the roster and counts the observations. The [external verifier](verify_876.py) independently reconstructs every checkpoint and log entry, including the shift, footprint size and phase count.

## Cost on identical endpoints

We selected ranks 1, 10, 19, 27, 36 and 45 in ascending order of translated uses, breaking ties by spelling. These six rules have 4, 12, 18, 27, 47 and 200 uses. Each variant proves the same segment from move 256 to 8,192, with the same imports, word, 80 × 80 frame, tile sharing and regular boundaries. Each round covers 47,616 moves per method.

* **Direct** uses the moving interpreter every 256 steps.
* **Internal** puts the local operations inside the same intervals.
* **Split** supplies a complete snapshot between successive operations. It uses the same 137 sources and 308 translated targets as internal replay.

| Method | Segments | Source bytes | Compiled bytes | Compile, s (1 / 2) | Separate replay, s (1 / 2) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 186 | 198,730 | 3,734,528 | 73.586 / 65.140 | 90.953 / 86.455 |
| Internal | 186 | 296,175 | 9,780,144 | 93.223 / 101.531 | 106.764 / 105.281 |
| Split | 843 | 751,682 | 16,747,944 | 108.980 / 82.826 | 122.279 / 103.805 |

Compared with splitting, internal reuse avoided 657 interior checkpoints in this sample and reduced compiled bytes by 41.6%. Direct replay also uses 186 segments. Direct replay used the least space and had the lowest aggregate times in both rounds. The timing order of internal and split replay reversed. The measurements do not establish a general speed advantage.

The [benchmark](benchmark_interval.py) rotates the method order across spellings and reverses the complete job order on the second pass. All [36 runs](interval-benchmark.csv) used Lean 4.37.1 with two Lean threads on an Apple M2 MacBook Air with other jobs active. Each compilation already checks the proof. A separate `leanchecker` process rechecks the new module against its built imports. The table separates the two wall times. Data include local source proofs and exclude search, import builds and the additional observational audit. The source hashes and compiled sizes agreed between rounds. Two passes on a busy host and a selected sample do not support a population estimate.

## Frequent sources

Across all 45 rules, 735 of the 980 sources were used only once. Retaining only those used at least twice leaves 245 sources and 833 targets. At a cutoff of 16 uses only two sources remain. Both belong to `LLLLLLLLLLLLRLRR`. [Lean checks](Frontier876/Examples.lean) that the sources at 336 and 704 have 58 and 56 uses. All 114 have a changed read. In 64, every read differs.

We followed up on this one word with [six further runs](interval-frequent.csv). The restricted variant keeps those two sources and replays all other moves directly. These 114 hits cover 1,824 of 7,936 moves.

| Method on this word | Source bytes | Compiled bytes | Compile, s (1 / 2) | Separate replay, s (1 / 2) |
| --- | ---: | ---: | ---: | ---: |
| Direct | 20,602 | 442,688 | 8.386 / 20.721 | 12.068 / 24.640 |
| Two sources | 25,999 | 519,336 | 8.471 / 18.152 | 13.363 / 17.678 |
| All 48 sources | 53,652 | 1,982,464 | 16.081 / 44.477 | 28.658 / 36.975 |

Keeping just the two frequent sources cut compiled bytes by 73.8% compared with all 48. It still used 17.3% more space than direct replay. Its timing relative to direct replay reversed between rounds. The two-source variant ran in the middle both times. The other two methods swapped places. All methods were slower in the second round, so changes in host load could explain the reversal. We selected this rule and cutoff after inspecting the frequency counts. A useful next test would fix the cutoff in advance, include more rules with heavily used sources and randomise method order over several repeats on an idle host.

## The 131,072-move control

The spelling `LLRRRRLRRLRLRLRR` has a proposed clock of 102,375,435. [The continuation](Double/LLRRRRLRRLRLRLRR.lean) lifts the 65,536-move proof to a larger frame. Eight separately importable blocks add 8,192 moves each with checks every 256 moves. The schedule replaces the old length and leaves 102,244,363 moves to the proposed entrance. No local matches are needed for this control.

The first positions beyond the old south and east edges occur at 81,826 and 86,091 in a separate reconstruction. The old rectangle was [−40, 24) × [−24, 40). The new one is [−40, 40)². At 131,072 the ant is at (0, 24) facing north. Four [nonzero cells](Double.lean) force any frame decoding to that endpoint to have at least 60 columns and 66 rows. For whole-tile extensions of the original rectangle both the southern row and the eastern column are necessary. This bound does not establish the smallest possible frame for the walk.

[Independent reconstruction](verify_double.py) checked 257 complete snapshots including the handoff and found 2,659 nonzero cells at the end. The snapshots contain 4,453 occupied tile slots with 894 distinct nonzero values. Sharing these literals reduces the UTF-8 size of the data expressions from 1,078,729 to 366,687 bytes. The comparison excludes declaration headers and proof text.

## Reproduction

From `studies/atlas-cohort`, regenerate the benchmark inputs and check the recorded data with

```sh
python3 -B benchmark_interval.py
python3 -B benchmark_interval.py --frequent
```

To repeat the timings on macOS or Linux, use new output files

```sh
python3 -B benchmark_interval.py --run > /tmp/interval.csv
python3 -B benchmark_interval.py --input /tmp/interval.csv
python3 -B benchmark_interval.py --frequent --run > /tmp/frequent.csv
python3 -B benchmark_interval.py --frequent --input /tmp/frequent.csv
```

The verifier checks the generated metadata, hashes and arithmetic. It cannot authenticate wall-clock measurements. See [the main commands](FRONTIER876.md#reproduction) for the batch proofs and control.
