# What does it cost to change one proof block?

[Raw timings](incremental-benchmark.csv) · [Driver](benchmark_incremental.py) · [Lean comparison](verify_incremental.py) · [Earlier sharing study](MODULES.md) · [Progress](PROGRESS.md)

**Keep tile values private for blocks that change independently.** When two blocks use the same tiles and are usually consumed together, giving that pair its own shared module saves source bytes while keeping the other pair independent. A single shared module gave the smallest complete package, but an edit to one tile used only by the first two blocks forced Lake to rebuild all four.

## The experiment

The same [control trajectory](MEGA.md) supplies four proofs, called `Part0` through `Part3`. They cover 8,192 moves each, from 524,288 to 557,056, with checkpoints every 512 moves. `Joined` combines all four. Each block keeps its own boundary snapshots. The source generator reuses [the previous experiment](benchmark_modules.py) for the first two layouts.

| Layout | Tile definitions | Nonzero literals | Lean modules |
| --- | --- | ---: | ---: |
| Local A/B | Each block defines its own repeated values. A and B are identical controls. | 491 | 6 |
| Global C | The common `Basis` defines 94 values used by multiple blocks. | 353 | 6 |
| Pairs D | `Tiles01` and `Tiles23` each define the 46 values used in both members of that pair. | 399 | 8 |

Here D is a **new layout**. The earlier study used that letter to label shared boundary snapshots.

Two separate edits change the expression for one tile from a hexadecimal numeral to that numeral plus zero. The value, all checkpoints and the proved walk stay fixed. The private tile appears nine times in `Part0` alone. The second tile appears 17 times in `Part0` and four times in `Part1`. Editing it means changing two local declarations in A/B, one declaration in `Basis` in C, or one declaration in `Tiles01` in D. This compares equivalent changes to one logical value, with different numbers of source files touched.

Each edit starts from a copy of the same fully built project. Two independently restored copies answer separate questions. How much work does Lake do if a consumer requests only the unrelated `Part3`? What if the consumer requests `Joined`? The timer excludes copying and source generation. Lake’s list of rebuilt modules must match the observed changes in timestamps or sizes of the generated `.olean` files.

## Incremental builds

| Edit and target | Local | Global | Pairs |
| --- | ---: | ---: | ---: |
| Private, `Part3` | 0 | 0 | 0 |
| Private, `Joined` | 2 | 2 | 2 |
| Two owners, `Part3` | 0 | 2 | 0 |
| Two owners, `Joined` | 3 | 6 | 4 |

Counts include rebuilt dependencies and the target when rebuilt. All rounds agreed. The second edit never changes the text of `Part3`. In C it changes the basis that `Part3` imports, so even a request for that block alone rebuilds the basis and the block. In D neither of the two affected blocks imports the other pair’s tile definitions.

| Measure | Local A/B | Global C | Pairs D |
| --- | ---: | ---: | ---: |
| Cold project, s | 10.704 | 11.012 (+3.25%) | 11.003 (+4.83%) |
| Cached join, ms | 155.61 | 158.16 (+2.10%) | 155.88 (+0.41%) |
| Private edit, Part3, ms | 156.42 | 157.99 (+1.66%) | 157.41 (+0.50%) |
| Private edit, Joined, s | 3.517 | 3.595 (+1.68%) | 3.337 (−5.09%) |
| Two owners, Part3, s | 0.155 | 3.983 (+2,453.60%) | 0.156 (+0.31%) |
| Two owners, Joined, s | 4.015 | 8.474 (+116.29%) | 4.112 (+5.42%) |
| Two owners, Joined, rebuilt bytes | 1,423,064 | 2,894,744 (+103.42%) | 1,430,368 (+0.51%) |

After the two-owner edit, the global layout took 95.87% to 124.49% longer than the local controls to rebuild the join. The median paired increase was **116.29%**. For the unrelated block, the local and paired layouts had only a cache check, while global sharing forced actual compilation. This explains the large ratio for that target. The first-block-only edit rebuilt the same two modules in every layout, and its join timing differences changed sign across rounds. Median absolute gaps between identical controls relative to their mean were 1.84% for the two-owner join and 5.70% for the private join.

Pairwise sharing cut total Lean source size by **11.22%** compared with local storage and raised total compiled size by 0.43%. Global sharing cut source by 16.52% and compiled size by 1.06%. The two-owner join timings for pairwise sharing ranged from 0.22% faster to 8.88% slower than the local controls. On this workload the main benefit of pairs is limiting which clients must rebuild.

## Selective imports

A separate phase measures fresh Lean processes reading an already built project. Single imports `Part3`. Adjacent imports `Part2` and `Part3`. Split imports `Part0` and `Part3`, reaching both pairs in D. Full imports `Joined`. Counts include each generated dependency once. They exclude the common prebuilt library, the package manifest and the import probe itself.

| Measure | Local A/B | Global C | Pairs D |
| --- | ---: | ---: | ---: |
| All sources, bytes | 200,752 | 167,585 (−16.52%) | 178,223 (−11.22%) |
| Single compiled bytes | 765,264 | 886,432 (+15.83%) | 811,032 (+5.98%) |
| Adjacent compiled bytes | 1,502,472 | 1,567,624 (+4.34%) | 1,508,368 (+0.39%) |
| Split compiled bytes | 1,447,752 | 1,528,416 (+5.57%) | 1,537,136 (+6.17%) |
| Full compiled bytes | 2,924,768 | 2,893,736 (−1.06%) | 2,937,288 (+0.43%) |

For one block the extra compiled bytes were **121,168** globally and **45,768** with pairs. For the adjacent blocks, pairwise sharing cost only 5,896 extra compiled bytes. The split consumer needs both pair modules, costing 89,384 extra bytes. It therefore matters which blocks a downstream proof actually imports.

| Measure | Local A/B | Global C | Pairs D |
| --- | ---: | ---: | ---: |
| Single import, ms | 137.41 | 134.81 (−1.52%) | 136.59 (−1.26%) |
| Adjacent import, ms | 137.03 | 135.47 (−1.19%) | 136.86 (−0.12%) |
| Split import, ms | 136.95 | 136.61 (−0.26%) | 139.41 (+1.30%) |
| Full import, ms | 138.19 | 136.01 (−1.61%) | 138.00 (+0.18%) |
| Single peak, MiB | 219.68 | 219.91 (+0.10%) | 219.67 (−0.01%) |
| Adjacent peak, MiB | 219.79 | 219.95 (+0.07%) | 219.88 (−0.01%) |
| Split peak, MiB | 219.85 | 219.98 (+0.06%) | 219.92 (+0.01%) |
| Full peak, MiB | 220.27 | 220.07 (−0.07%) | 220.35 (+0.05%) |

The global layout had lower single and adjacent import times in all four rounds, by a median of 1.52% and 1.19%. The corresponding gaps between the identical controls were 1.79% and 2.64%. The other import comparisons changed direction across rounds. Median import peaks all lie within 1 MiB of one another. These observations give little basis for choosing a layout by import time or memory alone.

## Proof and measurement checks

[`verify_incremental.py`](verify_incremental.py) reconstructs the 65 distinct clocks from blank using two independent walk representations. It compiles each of the three layouts before either change and after each isolated change. For all nine variants the [Lean bridge](verify_modules.py) checks the 68 snapshot occurrences, including three duplicated boundaries, against the existing `Mega` checkpoints. It joins the segment to the earlier proof from blank and audits the axioms of each segment and prefix theorem. The endpoint remains move 557,056 at (22, 12) facing south with 7,406 nonzero cells. A separate negative control replaced `+ 0` by `+ 1` in the global two-owner declaration. Lean rejected `Part1`. These experiments contribute no new moves to the schedule.

The 18-core M5 Pro ran macOS 27.2, Lean 4.37.1 and Python 3.13.12 with `LEAN_NUM_THREADS=2`. One-minute load samples ranged from 3.845 to 5.730 with median 5.024. Each phase used an excluded warm-up of A followed by `ABDC`, `BCAD`, `CDBA` and `DACB`. Every layout occurs once at each position and every ordered pair occurs once as immediate neighbours. Edit order alternates between rounds. The build phase contains 112 measured Lake commands. The import phase contains 192 measured Lean processes, three per target per layout per round, rotating the target order. The two phases were collected separately on the same host. The merged CSV labels the final import field as RSS in bytes and pads Lake rows with a dash for that import-only field. No timings were adjusted.

Each measurement includes process startup. Cold build time adds the initial `lake build Part3` to the subsequent `lake build Joined` that completes the same fresh project. A cached `Joined` build checks the unchanged project. Lake can compile independent modules concurrently. The number of modules rebuilt is more portable than the time ratio. Import RSS measures the entire process including runtime and dependencies. Each round uses the median of three fresh processes per import target, and the mean of its two identical local controls. The tables show medians over four rounds. Percentages use the median of the four within-round changes. These small samples describe this rule, frame, spacing and toolchain.

The [CSV audit](benchmark_incremental.py) regenerates the source fingerprints, requests, dependency sizes and expected invalidations. It checks host consistency, timing order, control sizes and agreement between both phases. Source bytes in build rows cover the complete project’s generated Lean modules. Import rows cover only the requested closure. `olean_bytes` in build rows counts all generated compiled modules present after the build, while `rebuilt_bytes` counts only the files rebuilt by that command. The stage labels `import1` to `import3` distinguish the three independent probes. The elapsed times and resident memory are empirical.

## Reproduction

From `studies/atlas-cohort` in the repository run

```sh
python3 -B benchmark_incremental.py
python3 -B verify_incremental.py
```

The first command audits the stored table. The second rebuilds all proof variants. To collect and check an independent timing run on macOS or Linux, use a fresh output path.

```sh
python3 -B benchmark_incremental.py --run > /tmp/atlas-incremental.csv
python3 -B benchmark_incremental.py --input /tmp/atlas-incremental.csv
```
