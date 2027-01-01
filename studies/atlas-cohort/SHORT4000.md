# One failed start can hide later interruptions

[Eight blank walks](short4000-verified.csv) · [All lags](Short4000.lean) · [Corners](Short4000/Corners.lean) · [Four witnesses](Short4000/Witnesses.lean) · [Audit](verify_short4000.py)

A one-move wait for a passing rectangle has **three different outcomes** among these walks. At periods 806 and 916 every positive multiple works from the next move. At period 148 the larger multiples first work seven moves later. At period 228 two larger multiples start working and then stop for thirty starts each.

Here $T$ is the first observational translation. At offset $i$ the proposed rectangle starts at $T+i$. For least period $p$ and displacement $d$, the only possible lags and displacements are $pm$ and $md$ with positive integer $m$. The [Lean classification](Short4000.lean) tests every start, lag and signed displacement. At each fixed start the successful multipliers form an initial segment, possibly empty or unbounded. The segment can shrink as the start advances.

## The same thirty residues at twice the multiplier

For [`LLRLRLLLRLRLRRRR`](Short4000/RegionLLRLRLLLRLRLRRRR.lean), $T=3{,}852{,}098$, $p=228$ and $d=(2,2)$. The following intervals exclude their right endpoints.

| Multiplier | First passing offset | Later failed offsets | Sole unequal comparison during the interruption |
| --- | ---: | --- | --- |
| 1–3 | 1 | None | |
| 4 | 1 | [193,223) | $(76,71)$ compares 1 with 0 |
| 5–7 | 223 | None | |
| 8 | 223 | [421,451) | $(78,81)$ compares 2 with 0 |
| 9 or more | 451 | None | |

For each offset from 193 through 222, adding one period restores multiplier 4 and interrupts multiplier 8. Both interruptions place a marked cell at the northwest corner of the tight departure box. The second mark lies **two columns east and ten rows north** of the first. Translating the old mark by the drift would instead land at $(78,73)$. The [discrepancy theorem](Short4000/Corners.lean) gives the exact unequal comparisons in all copies after each multiplier first passes. Both interruptions are confined to copy zero.

## A longer interruption needs more than one cell

For [`LLRRRLRLRLLRLRLL`](Short4000/RegionLLRRRLRLRLLRLRLL.lean), $T=3{,}595{,}334$, $p=1{,}962$ and $d=(-5,-9)$. Multiplier 8 first works at offset 220. It fails again for **938 consecutive starts**, from offset 1,010 through 1,947. The same thing happens one period later, from 2,972 through 3,909. Which physical sites suffice to exhibit a field disagreement at every one of these 1,876 starts?

| Offsets covered, inclusive | One sufficient site | Offsets one cycle later | Translated site |
| --- | --- | --- | --- |
| 1,010–1,047 | $(-86,-159)$ | 2,972–3,009 | $(-91,-168)$ |
| 1,048–1,947 | $(-87,-160)$ | 3,010–3,909 | $(-92,-169)$ |

The table gives one choice of witnesses. The [minimum proof](Short4000/Witnesses.lean) shows why **four sites are necessary**. Pick the first and last starts of both interruptions. For each pair of those four starts, no marked site can satisfy both sets of edge bounds. This excludes a common witness even when one may choose any cell on the plane, any translated copy and either field value. The discrepancy is tested at that cell and its translate at the proposed lag.

## Eight walks from blank

The [first three](Short4000/Pilot.lean) reach at most 3,750,000 moves. [Five more](Short4000/Rows.lean) take the limit to four million. Selection uses $T+p$ from the [roster](next-4000000.csv), whose failure intervals include both endpoints. The two wait columns below give offsets from $T$ to the first rectangle and to the first start where every positive multiplier works. All positive multipliers continue to work after the latter start.

| Rule | Period | First | All | Multipliers with later interruptions |
| --- | ---: | ---: | ---: | --- |
| [`LRLLRLRLRLLLL`](Short4000/RegionLRLLRLRLRLLLL.lean) | 1,070 | 2 | 2,268 | 2, 29, 30, 33 |
| [`LLRRRLRLRLLRLRLL`](Short4000/RegionLLRRRLRLRLLRLRLL.lean) | 1,962 | 220 | 5,850 | 8 twice, 9 once |
| [`LRRRRRLRRLLRLR`](Short4000/RegionLRRRRRLRRLLRLR.lean) | 148 | 1 | 8 | None |
| [`LLRRLLRRRLRLL`](Short4000/RegionLLRRLLRRRLRLL.lean) | 386 | 84 | 84 | None |
| [`LLRLRLRRRLLRLR`](Short4000/RegionLLRLRLRRRLLRLR.lean) | 806 | 1 | 1 | None |
| [`LLRLRLLLRRRLRLLL`](Short4000/RegionLLRLRLLLRRRLRLLL.lean) | 916 | 1 | 1 | None |
| [`LLRLRLLLRLRLRRRR`](Short4000/RegionLLRLRLLLRLRLRRRR.lean) | 228 | 1 | 451 | 4, 8 |
| [`LRLRLRLRRLRLRRL`](Short4000/RegionLRLRLRLRRLRLRRL.lean) | 834 | 102 | 102 | None |

All eight are primitive and flexible. Replaying 29,937,438 moves gives 6,350 departures across the eight periods. The first-rectangle waits total 412 moves. At period 916 the [spatial periods](Short4000/Profiles.lean) along $(1,-1)$ are $(6,6,6,3)$ for ordered traversal, visit counts, allowed phases and forced sites. The other seven retain their ordered period at all four levels.

There are 151 runs of equal departure boxes against a bound of 156. Two changes across period boundaries and three paired slides account for the difference. [All three slides](Short4000/Slides.lean) occur at period 386. The transition from offset 14 to 15 lies before the first success, while those at offsets 144 and 270 come after it. The reusable [counting argument](Short4000/Paired.lean) takes any sorted list of certified interior pairs that accounts for the full deficit and excludes further pairs or a changed wrap.

## Reproduce

The generator normally certifies 2,048 moves between checkpoints. It subdivides four costly intervals into eight adjacent 256-move proofs each, preserving both original boundary states. The intervals end at moves 1,171,456 and 2,031,616 on the period-1,962 path and at moves 1,345,536 and 1,378,304 on the period-834 path. In this run, the module containing move 2,031,616 took 2,105 seconds in its original form on the M5 Pro and 114 seconds with the split on the M2. The hardware, caches and background workloads differed, so these are diagnostic timings.

Run in this directory with the pinned Lean toolchain.

```sh
LEAN_NUM_THREADS=1 python3 -B verify_short4000.py --pilot
LEAN_NUM_THREADS=1 python3 -B verify_short4000.py
```

The audit regenerates proposed certificates, builds the proofs, checks axioms and compares the typed exports with a separate blank replay. It also recovers the 24 extremal marks from 1,482 marked cells on the four walks that need additional lag bounds. Use `--atlas /path/to/atlas/data/highways.csv` for clocks and shapes, `--decider /path/to/turmite-autoresearch` for the archived numerical tests and `--fresh` for a costly replay of imported proofs.

```lean
import Short4000
open AtlasFrontier.Short4000
#check spectrum
#check simultaneous
#check LLRLRLLLRLRLRRRR.doubled
#check LLRLRLLLRLRLRRRR.discrepancies
#check LLRRRLRLRLLRLRLL.minimum_witnesses
#check LLRRLLRRRLRLL.sides
#check filled
#check spatial_reductions
```

## Attribution

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits all eight highway reports to the Langton’s Ant Project. The project lists the period-228 word [literally](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62740&fields=1023) and the period-1,962 word in [whole-word mirror form](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54947&fields=1023). We build on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). McNamara’s [archived rectangle decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) agreed on 2,308 finite checks across the eight rules and their mirrors, including 1,420 at longer lags. See [NOTICE](../../NOTICE.md).
