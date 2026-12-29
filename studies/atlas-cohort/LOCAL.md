# Reusing local computations in blank walks

[Lean guide](../../docs/LocalReplay.md) · [55 classifications](FRONTIER726.md) · [Earlier checkpoint study](REUSE.md) · [Review](REVIEW726.md)

**A local proof can be reused even when the initial colours differ.** It suffices to match the starting pose up to translation and check the turns required at each departure cell. The final target tape still depends on its own starting phases. The stronger test of phase agreement also reproduces each read.

The proofs work. For the short matches in this study, checking them and splitting the walk at their boundaries cost more overall than regular replay in our timing sample. We recommend regular checkpoints by default.

## Same turns, different reads

Consider the primitive word `LLLRLLLLRLLLLLRL`. On its blank walk compare 64 moves starting at 2,944 and 3,712. Translate the first start by (−2, 2). The [Lean example](LocalStudy/TurnExample.lean) proves that all **65 poses** coincide under translation. The 64 reads agree except at the two departures below.

| Offset | Source phase | Target phase | Both turns |
| ---: | ---: | ---: | --- |
| 16 | 7 | 4 | Left |
| 17 | 7 | 15 | Left |

One target cell ends at zero after a wrap where its source partner ends at eight. Copying the source colours would corrupt the tape. [TurnReplay](../../TurmiteInterop/TurnReplay.lean) checks the number of visits to each of 16 cells, verifies that the two starting phases give the same turns for that many visits, and computes each final target phase modulo 16. The result is a proof from blank to the complete state at move 3,776. The stronger phase test fails on this example.

This is a finite instance of the sitewise choice in the [fixed-path analysis](../primitive-highways/Note.md). It illustrates why a repeated position sequence can conceal different observations. It gives no infinite-period conclusion by itself. The 64 moves are a separate experiment and add nothing to the census.

## Two kinds of reuse in the 55 proofs

* **Transfer the first 256 moves between different words.** Forty openings use direct checks. The [other 15](Frontier726/Seeds.lean) borrow from 11 distinct donors. Fourteen transfers come from older proofs and one uses a donor from this batch. The donor endpoint accounts for every step by summing the final phases on distinct cells. No wrap or unlisted increment is possible. Equal lengths and agreement on the used letters then suffice to [prove the same states](../../TurmiteInterop/SeedTransfer.lean) at every time through 256.
* **Translate an earlier 16-move block of the same word.** From move 256 to 4,096 the generator searches disjoint aligned blocks. It keys on heading and the sequence of read phases. [LocalReplay](../../TurmiteInterop/LocalReplay.lean) checks a source once, verifies agreement on its departure cells at the translated start and transports the computation while preserving the target background. [Trail.sound](Frontier726/Trail.lean) joins the resulting segments and direct checks.

For instance, on `LLLLLLLLRRLRRLRL` the block at move 464 translates by (−2, −2) to the one at 2,112. It needs four departure cells. The [occurrence log](LocalStudy/Index.lean) proves both starts from blank, a nonzero shift, equality of the translated positions, headings and reads for each departure, and separation of successive target intervals. Its counts agree with the [proof records](Frontier726/Reuse.lean) for each spelling. The general checker accepts any suitable source state. The Lean log is a separate existence proof with matching totals. The connection between individual log entries and the actual generated proof leaves is checked computationally. The [verifier](verify_726.py) regenerates both files and compares every exported time, shift and footprint size with the proposed matches.

Across 43 words the generator counts 230 distinct sources. Lean counts **271 translated targets** with 2,499 footprint entries counted per use. The two techniques together account for **8,176 target moves** out of 225,280 (3.63%). Opening transfers account for 3,840 of the 14,080 opening moves. The translations account for 4,336 of the remaining 211,200 moves (2.05%). This counts the span of the target segments. Donor proofs, input checks, additional snapshots and composition still cost work.

## Reusing a new proof for an older word

In the 15 chosen pairs, the first divergence follows 268 to 380 identical moves, before the next regular checkpoint at 512. A [broader search](report_local.py) compared each new rule with all equal-length words among the 615 previous prefixes and all preceding additions in the selection order. Exactly one pair in this search shares at least 512 moves. The generator had already used another donor for its first 256.

The [new proof](LocalStudy/Transfer.lean) runs in the opposite direction. It uses the 1,280-move checkpoint of the new word `LRLRLRRLRRLLRLRR`, then checks 47 moves. The 302 occupied cells have phase sum 1,327 and maximum phase 12. The two words agree on letters 0 through 11. [SeedTransfer.walk_eq](../../TurmiteInterop/SeedTransfer.lean) proves equality of the **complete states at every time through 1,327**. At move 1,328 the new word reaches (−4, 0) and the older `LRLRLRRLRRLLLRRR` reaches (−4, −2). Lean verifies this split too.

The [schedule](Frontier726/Schedule.lean) replaces the older 256-move endpoint with this transferred endpoint. That adds 1,071 certified moves outside the 55 new rows. There is no dependency cycle. The transfer uses a new proof whose opening comes from a third word.

## Does a longer block help?

[Searching](report_local.py) the same 55 continuations by block width gives the following target counts. Each comparison uses the first aligned occurrence of a key within that word, requires equal incoming heading and excludes a zero displacement from that occurrence. These are separate computational searches with overlapping ranges. Only the phase column at width 16 is used throughout the batch proofs.

| Moves | Matching phases | Matching turns |
| ---: | ---: | ---: |
| 8 | 2,437 | 13,867 |
| 16 | 271 | 899 |
| 32 | 19 | 31 |
| 64 | 1 | 2 |
| 128 or 256 | 0 | 0 |

Shortening a block finds many more matches. It also multiplies the number of potential boundaries at which an implementation has to establish the next state.

## Long control through move 65,536

For `LLRRRRLRRLRLRLRR` the old square first fails at move 33,404 at (0, 24). A [padding theorem](Continue/Bridge.lean) transports the prior 32,768-move segment to [−40, 24) × [−24, 40) by checking the new tile placement and zero padding. It proves equality of the whole decoded state. Four independent blocks of 8,192 moves, each with 256-move intervals, then reach **(−2, −22), heading south**. The [composition](Continue/LLRRRRLRRLRLRLRR.lean) proves the exact board too. There remain 102,309,899 moves to the proposed clock of 102,375,435.

The 129 snapshots including the widened start occupy 1,478 nonzero tile slots with 434 distinct packed values. Shared data expressions occupy 147,747 UTF-8 bytes, against 341,153 with independent literals. This comparison excludes declaration and proof text. It measures source representation only.

### Reusing a computation across the two halves

For aligned 16-move blocks there was one duplicate phase key in the entire walk and none crossing halves. The turn criterion gave 281 duplicates, 133 with their first match in the earlier half and a target in the later half. No aligned key repeated at widths 128 or 256.

Next, allow every integer start. The source must fit inside moves 0–32,767, the target inside 32,768–65,535. The starting headings must agree. Only translations are considered. The [search](generate_local.py) compares exact sequences and uses prefix closure to find the maximum length. Maximality and uniqueness in this scope are computational results. Lean checks the following actual matches.

| Criterion | Moves | Source start | Target start | Translation |
| --- | ---: | ---: | ---: | --- |
| Equal phases, longest | 31 | 13,606 | 50,362 | (−10, 14) |
| Equal turns at the same pair | 43 | 13,606 | 50,362 | (−10, 14) |
| Equal turns, longest | 50 | 28,203 | 35,553 | (−1, 1) |

At offset 31 of the first pair the reads are 5 and 3. The last pair starts with 2 and 5 and has 11 differing reads in the search. [An alternative Lean proof](LocalStudy/Control.lean) uses the two turn matches for **93 moves** and reaches the very same complete endpoint at 65,536. The 31 moves overlap the 43. The schedule uses the direct continuation and counts this walk once.

## Cost of the translated checks

[The benchmark](benchmark_local.py) compares 18 words in groups 1, 4 and 7 of the generator, covering 69,120 moves after the opening. The groups were chosen after pilot work to sample different hit rates, including the group with most hits. Each encoding uses the same endpoints and imports. The order rotates across the groups. Each module was compiled and replayed once on an M2 MacBook Air alongside other workloads. See [the raw measurements](local-benchmark.csv).

| Encoding | Intervals | Source bytes | Compiled bytes | Compile s | Replay s | Total s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 translated blocks plus direct checks | 635 | 470,174 | 9,769,896 | 111.654 | 138.383 | 250.037 |
| Direct checks at identical splits | 635 | 448,461 | 8,084,048 | 83.132 | 88.295 | 171.427 |
| Direct checks every 256 moves | 270 | 221,858 | 4,055,240 | 75.892 | 85.501 | 161.393 |

The first two rows compare methods at fixed boundaries, including the 99 source checks in the first row. Comparing the two direct methods measures the effect of introducing additional splits in this sample. Timings include process startup and replay against built imports. They exclude generation, opening transfer, the occurrence log and verification of imported panels.

The translated version had the highest combined time in each group. Group 1 had the largest difference. The translated module ran first in that group. Startup effects and host contention could both have affected the result. Excluding it leaves 127.951, 109.872 and 106.603 seconds respectively. These single runs on a selected sample cannot estimate a general slowdown. The next experiment should test substitutions **inside** a regular interval, keeping one endpoint check for the interval. Measure the cost of finding matches, checking them and verifying the surrounding work on a quiet host.

## Reproduction

Run the [study checks](FRONTIER726.md#reproduction) first. From this directory run the following to repeat the searches and validate the archived benchmark inputs and arithmetic.

```sh
python3 -B report_local.py
python3 -B benchmark_local.py
```

For a new timing experiment on macOS or Linux, run `python3 -B benchmark_local.py --run > /new/path/local.csv`, then `python3 -B benchmark_local.py --input /new/path/local.csv`. The bundled timings are observations on the machine described above.
