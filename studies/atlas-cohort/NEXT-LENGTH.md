# Six cells south, five west

[Previous two walks](BY-LENGTH.md) · [Proposed tests](spatial-length-probes.csv) · [Lean results](NextLength.lean) · [Typed rows](next-length.csv)

The next two residue tests attain the minimum cost in the [full-hull model](ByLength/Model.lean). The southward walk needs **12 endpoint readings** to prove its count period, and the westward walk needs **10**. A second proof can use a class of known count one. That information lets us prove the count, phase and forced-site periods together for **12 and 4 readings**, respectively. Each price assumes a certified translating block, its departure hull and the two endpoint boards.

## Two blank walks

| Rule | Least lag | Drift | Position | Pose and turns | Observations | Rectangle |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| [LLRRLRRRLRLLL](NextLength/South.lean) | 2,632 | (0, −12) | 6,808,535 | 6,808,536 | 6,808,537 | 6,808,546 |
| [LRLRLRRRRLLRLRL](NextLength/West.lean) | 1,168 | (−8, 0) | 8,463,966 | 8,463,967 | 8,463,968 | 8,464,355 |

Both words are primitive and flexible. Each has four distinct earliest starts, minimizing over positive lags. The first rectangle follows the first repeating observations by 9 and 387 moves. The replays start from blank and end one least lag after the observation onset, at 6,811,169 and 8,465,136 moves. Their 15,276,305 moves include 3,800 repeating departures. The consecutive hulls form 25 and 17 constant runs, attaining both bounds.

All spatial periods here refer to shifts in the primitive direction, (0, −1) south and (−1, 0) west. In each walk all four least periods coincide, **12 south and 8 west**. [`spatial`](NextLength.lean) uses `ordered` for the ordered itinerary and `Levels` for the visit counts, available phase sets and forced sites.

## Which shifts survive?

For a block of *P* departures with drift *dg*, shifting by *d* primitive steps preserves counts. Any preserving shift *k* must satisfy *d* ∣ *kP* by [conservation of the sum of class representatives](../../TurmiteInterop/VisitMass.lean). For testing minimality, it suffices to exclude the surviving proper divisors of *d*.

* **South.** The proper divisors surviving 12 ∣ 2,632*k* are 3 and 6. A single mismatch at shift 6 excludes both. Without the length test, shift 4 also needs an obstruction.
* **West.** Every divisor survives 8 ∣ 1,168*k*. A mismatch at shift 4 excludes 1, 2 and 4. The saving here comes from a cheaper choice of classes.

A class consists of all copies of a cell under integer multiples of the full drift. Each listed label is outside the hull. The proof lists all representatives inside the hull, sums their symbols at each endpoint, and subtracts modulo the word length. Each departure contributes one to this difference, including departures that wrap the symbol to zero.

| Walk | Label | All cells in the hull | Initial sum | Final sum | Count residue |
| --- | --- | --- | ---: | ---: | ---: |
| [South](NextLength/Length2632.lean) | (174, 0) | (174, −120), (174, −108), (174, −96) | 11 | 12 | 1 mod 13 |
| Shift 6 | (174, −6) | (174, −114), (174, −102), (174, −90) | 2 | 4 | 2 mod 13 |
| [West](NextLength/Length1168.lean) | (1, 114) | (−263, 114), (−255, 114) | 0 | 4 | 4 mod 15 |
| Shift 4 | (−3, 114) | (−267, 114), (−259, 114), (−251, 114) | 0 | 3 | 3 mod 15 |

The [original count table](spatial-probes20.csv) illustrates the distinction between counts and residues. For the first two southward classes it reports 14 and 15 departures. The [control at those sites](NextLength/Original2632.lean) reduces the proposed counts modulo 13 and proves residues 1 and 2. The independent numerical replay also checks the original counts. Residues alone do not determine them.

## A lower bound that rounds only once

In the [query model](ByLength/Queries.lean), each distinct physical cell in the complete hull covers is charged once, with one symbol read per endpoint. Comparisons may reuse a class. A [bound on the number of comparisons](../../TurmiteInterop/ComparisonCost.lean) alone cannot determine this cost.

Suppose the span *d* is even, say *d* = 2*h*, and the lag is even. Any sufficient test list has to distinguish a pair at an offset divisible by *h*. At least one side contains an actual departure. For a westward or southward drift, both classes lie on the same row or column. They differ modulo 2*h* but agree modulo *h*. Their union is therefore exactly one residue class modulo *h* on that line. In a hull of length *L* along the drift, the pair costs at least **⌊L / h⌋ cells**. The [interval lemma](NextLength/Interval.lean) handles an arbitrary injective line of cells. [`Axis.charge`](NextLength/Axis.lean) connects it to measured drift classes and [`Axis.filtered`](NextLength/Minimum.lean) gives the bound.

* South has closed hull [170, 189] × [−123, −88]. Its height is 36 and *h* = 6, giving at least six cells.
* West has closed hull [−269, −248] × [112, 140]. Its width is 22 and *h* = 4, giving at least five cells. Rounding down separately for each class would give only 2 + 2 = 4.

The table attains both bounds. Lean also proves the optima in the [comparison-only model](ByLength/Pairwise.lean). South then needs a second pair with offset divisible by 4. No unordered pair can serve both 6 and 4, since a common multiple is a full span. Each of the at least three classes costs at least ⌊36 / 12⌋ = 3 cells. Sharing one class attains nine. West already attains five cells without the length test.

| Count certificate | South comparisons | South readings | West comparisons | West readings |
| --- | ---: | ---: | ---: | ---: |
| Original classes | 2 | 24 | 1 | 12 |
| [Cheaper classes](spatial-probes18.csv) | 2 | 18 | 1 | 10 |
| [Length first](spatial-length-probes.csv) | 1 | 12 | 1 | 10 |

The cheaper and length-first rows attain the respective minima in the two models. The [control proofs](NextLength/Compare.lean) apply all three choices to the same certified walks.

## Reusing a singleton from the scan

The block scan already proves that one class has exactly one departure. Its initial phase can vary. The southward label (188, 4) and the westward label (6, 116) each have three possible representatives in their hull, but the scan supplies the count directly. No endpoint reading is needed for these six possible cells.

[The second model](NextLength/Anchor.lean) allows one such class as an anchor. Every shifted class has a full hull cover and a residue large enough to force phase zero, starting at three visits south and six west. All proper divisors must be excluded again. This argument uses the [forced-site test](Grouped/Forced.lean) to settle all three site laws together.

| Anchor | Shift | Shifted class in the hull | Initial sum | Final sum | Residue |
| --- | ---: | --- | ---: | ---: | ---: |
| [South](NextLength/Fixed2632.lean) (188, 4) | 6 | (188, −122), (188, −110), (188, −98) | 2 | 6 | 4 |
| Same | 4 | (188, −120), (188, −108), (188, −96) | 4 | 10 | 6 |
| [West](NextLength/Fixed1168.lean) (6, 116) | 4 | (−262, 116), (−254, 116) | 0 | 7 | 7 |

With one known singleton the southward proof needs two distinct offsets, each costing at least three cells. West requires at least one offset and at least ⌊22 / 8⌋ = 2 cells. Both minima are attained. The one-anchor proof alone uses 16 readings across the two walks. The length-filtered count tests use 22 readings on disjoint cells, so running both routes uses 38. These bounds concern the proof formats described here. They do not measure the work of certifying the underlying replays, nor do they apply to unrestricted access to the trace.

## Proof timings

Six rounds on a shared M2 MacBook Air with Lean 4.37.1 used every permutation of the three methods, alternating which walk came first. Each trial used a fresh one-thread process and synchronous elaboration. Timers bracketed the `probes` and `from_probes` commands with the same imports for each method on a walk. The intervals include cover checks and application of the count criterion. They exclude imports, definitions, the blank replays, the separate minimum and forced-site arguments, and file output.

| Walk and choice | Total milliseconds by round | Median (ms) |
| --- | --- | ---: |
| South original | 234.77, 223.35, 222.47, 241.05, 245.66, 226.71 | 230.74 |
| South cheaper | 185.32, 186.37, 181.06, 182.03, 173.82, 183.87 | 182.95 |
| South length | 136.63, 145.96, 125.67, 135.69, 133.93, 141.60 | 136.16 |
| West original | 139.52, 145.41, 130.21, 145.76, 140.11, 153.01 | 142.76 |
| West cheaper | 146.36, 122.77, 121.59, 126.31, 142.44, 122.38 | 124.54 |
| West length | 122.62, 133.74, 126.62, 122.78, 141.41, 128.86 | 127.74 |

South improved at each step in all six rounds. On the westward walk, changing the classes lowered the median. Applying the length criterion to those same classes gave a slightly higher median. These measurements describe the local proofs and include differences in trial lookup and elaboration. They cannot establish an end-to-end campaign speedup.

## Reproduction

From `studies/atlas-cohort`, the first command regenerates 953 Lean modules in memory, independently simulates two periods after the observation onset, checks the three comparison tables and searches for the least costs over the finite classes. The second adds the Lean build, [CSV export](NextLengthExport.lean) and axiom audit. Add `--atlas /path/to/data/highways.csv` for the pinned records or `--fresh` for a full import-closure recheck. The last command repeats the timing experiment with a new output file.

```sh
python3 -B verify_next_length.py --numerical
LEAN_NUM_THREADS=2 python3 -B verify_next_length.py
python3 -B verify_next_length.py --benchmark /tmp/next-length-run.csv
```

```lean
import NextLength.Compare
open AtlasFrontier.NextLength

#check roster
#check passes
#check spatial
#check exact_levels
#check Axis.filtered
#check Axis.unfiltered
#check LLRRLRRRLRLLL.optimal
#check LRLRLRRRRLLRLRL.pairwise_optimal
#check LRLRLRRRRLLRLRL.anchor_optimal
```
