# A complete 102,375,435-move control from blank

[Main theorems](Mega100.lean) · [Replay](Mega100/LLRRRRLRRLRLRLRR.lean) · [Schedule](Control100.lean) · [Previous prefix](MEGA88.md)

Lean verifies the complete walk from blank. The new [bridge](Mega100.lean) for `LLRRRRLRRLRLRLRR` connects the walk from blank to the previously conditional [terminal certificate](Mega56Handoff.lean). It adds 10,092,544 moves from 92,274,688 to 102,367,232, then reuses 8,203 moves to the survey clock.

## Three sharp times

The [Atlas source](frontier256-sources.csv#L114) supplied the rule and [period certificate](Frontier/Atlas/LLRRRRLRRLRLRLRR.lean). The rule is primitive. The least positional lag is 208 and the drift is (−2, −2). For **every** positive multiplier *m*, the lag 208*m* and displacement (−2*m*, −2*m*) have the following sharp thresholds. No other positive lag and displacement qualify.

| Property | First start, inclusive |
| --- | ---: |
| Position | 102,375,434 |
| Pose and full observation | 102,375,435 |
| Rectangle | 102,375,679 |

The [clock proof](Mega100/Times.lean) checks a final position mismatch, alignment with unequal headings, and the original Atlas entrance. The [lag proof](Mega100/Lags.lean) uses Tim McNamara’s rectangle test. A panel containing the proposed departures must have matching translated fields over its whole forward sweep. At offset 244 from the observation onset *T*, the 7 × 10 panel [−308, −302] × [−194, −185] works. The agreement extends through the [southwest quadrant](Mega100/Region.lean) with northeast corner (−302, −185).

At all 244 preceding starts since *T*, the forced site (−301, −185) has phase 10. One proposed lag later its translate has phase 9 for every multiplier. This blocks every possible containing panel. Once the site falls outside the hull, the unequal pair persists harmlessly.

## Counting sites and copies

The [complete comparison](Mega100/Comparisons.lean) and [hull proof](Mega100/Contacts.lean) isolate a rectangle of unequal sites. Its southwest corner is the forced site above. The upper edges of the departure hull cut it down as the start advances.

| Offset from *T*, inclusive | Northeast corner | Distinct physical clashes |
| --- | --- | ---: |
| 0–2 | (−299, −182) | 12 |
| 3–35 | (−299, −183) | 9 |
| 36–121 | (−300, −183) | 6 |
| 122–204 | (−301, −183) | 3 |
| 205–210 | (−301, −184) | 2 |
| 211–243 | (−301, −185) | 1 |

That gives **1,143 start–site pairs** per multiplier. Only at lag 208 does the first translated copy count some a second time. It repeats (−301, −185) at offsets 0–35 and (−301, −184) at offsets 0–2, for **1,182** comparisons indexed by start, site and copy. These overlaps show why the [single-copy theorem](LastFailure/Intervals.lean) assumes an earlier rectangle pass.

## The sharp clearance time

The [visit plan](../../TurmiteInterop/VisitTransport.lean) uses *T* = 102,375,435, period 208. A cut *K* is clear when *K* > *T* and no position at or after *K* appears at any time through *T* + 208, inclusive. The [west-edge bound](Mega100/Visits.lean) gives *T* + 1,908. The [sharp proof](Clear100.lean) brings this forward by 1,436 moves to **102,375,907** (*T* + 472).

* At offsets 155 and 471 the head visits the same site (−305, −191).
* From offset 472 every departure lies in the union of the southwest quadrants with corners (−306, −187) and (−304, −192). Checking one block suffices because the drift preserves both quadrants.
* At offset 209, after all writes through offset 208, the union has zero phases everywhere. The [local check](Clear100/Sharp.lean) uses only 1,246 candidate cells inside the final frame. The head starts and finishes this prefix outside the union.

Why does zero suffice here? The [corner theorem](../../TurmiteInterop/Corner.lean) applies to a mixed word from blank, with both endpoints outside a set closed towards any one corner. In the southwest case, suppose a visited site in the set minimizes *x* + *y*. Its south and west neighbours cannot have been visited. Every passage connects the north and east neighbours. Lattice parity fixes the incoming axis at that site, so every passage forces the same turn. Returning its phase to zero would require a whole word containing both turns. This proves the set was untouched. In general a zero phase at an individual site does not certify absence of visits.

Using [Jillhewar and McNamara’s grouping by the full displacement](../../NOTICE.md#visit-counts-and-atlas-census), the minimum number of whole-history visits is one in every 208-move block beginning at or after this cut. A departure in that range visits a site used exactly once in the entire walk if and only if the offset from *T* modulo 208 is 2, 8, 30 or 116.

[Classification](Frontier/Classification.lean) gives flexibility of the **same path**. Allowing arbitrary initial tapes, every positive multiple of 208 occurs as a least observation period and some compatible tape gives no observational highway.

## Replay and verification

All 616 blocks of 16,384 moves use the earlier [guard](Mega88/Guard.lean) to check physical departures in the 595 × 557 terminal frame. Two first exits split blocks, making 618 proof modules.

| Storage before exit | First outside landing | Clock | Expansion | Split of 1,024 |
| --- | --- | ---: | --- | ---: |
| 592 × 560 | (−58, 280) | 92,794,292 | North | 436 + 588 |
| 592 × 576 | (−313, 6) | 95,313,813 | West | 917 + 107 |

At 102,367,232 the ant is at (−250, −216) facing north. The [join](Mega100/Join.lean) compares all 36 strips of the 608 × 576 storage frame, including its overhang, and proves equality of the unbounded states. The **249,011 nonzero sites** reach every edge of the smaller frame. An independent numerical walk counts 266,227 distinct departure sites by this checkpoint.

The [866-row schedule](Control100.lean) changes only index 238. It accounts for 131,074,618 moves with 1,675,193,129,995 remaining to the survey clocks. The [export](Schedule100Export.lean) requires both the unconditional classification and the visit theorem.

Run from `studies/atlas-cohort` with sufficient time and disk space for the previous replay stages.

```bash
LEAN_NUM_THREADS=2 python3 -B verify_mega100.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Mega100
LEAN_NUM_THREADS=2 python3 -B verify_control100.py
LEAN_NUM_THREADS=2 python3 -B verify_clear100.py
lake env lean --run Schedule100Export.lean
```

The [verifier](verify_mega100.py) regenerates the [continuation](generate_mega100.py), rejects 21 malformed plans, checks the 9,964 direct intervals and compares 9,967 snapshots at 9,965 clocks against unreduced visit counts. Use `--fresh` for an additional replay of the full import closure. To check just the corner argument and its application conditional on the checkpoint, run `python3 -B verify_clear100.py --conditional`.

### Verification record

The full Lean build, the 866-row export and 10,848 declaration audits passed. Only standard Lean axioms appeared. We independently replayed the 634 new library modules in the kernel against their compiled imports. All 9,967 snapshot comparisons passed, including the recovery checks after an interruption to external storage.
