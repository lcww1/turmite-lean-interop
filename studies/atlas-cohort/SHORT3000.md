# When the least lag stays available but longer lags fail

[Thirteen blank replays](short3000-verified.csv) · [All-lag theorem](Short3000.lean) · [Period 224 proof](Short3000/Exceptional.lean) · [One-turn comparison](Short3000/Neighbour.lean)

A rectangle for `LLRLRRLRLLLRR` works at the least lag of 224 from move **2,856,157** onwards. At 19 times that lag, rectangles also start working at 2,856,157, then disappear and return **three times**. At 24 times the lag there are three further interruptions. Simultaneous availability at every admissible lag starts only at **2,858,314**.

## Which starts work?

Write $T$ for the first observational translation, $p$ for the least positional period and $d$ for its drift. At start $S$ we ask whether some rectangle certifies the translation over a given lag and displacement, as in [`Good`](LastFailure/Schedule.lean). For each of the [thirteen walks](Short3000/Rows.lean), every possible pair has the form $(pm,md)$ with positive integer $m$. At any fixed start the successful multipliers form an initial segment, possibly empty or unbounded. The theorem `downward` needs only the ordering of the multipliers.

For twelve walks **every** multiplier works from the first rectangle onwards. For the thirteenth, `LLRLRRLRLLLRR`, $T=2{,}855{,}905$, $p=224$ and $d=(2,2)$. The table gives every exception to uninterrupted availability after each multiplier's first success. All entries are offsets $S-T$ and each interval excludes its right endpoint.

| Multiplier | First success | Subsequent failed starts |
| --- | ---: | --- |
| 1–18 | 252 | None |
| 19 | 252 | [315,535), [539,759), [1285,1289) |
| 20 | 759 | [987,1289) |
| 21 | 759 | [763,1289) |
| 22–23 | 1,289 | None |
| 24 | 1,289 | [1957,1961), [2181,2185), [2405,2409) |
| 25 | 1,289 | [1733,2409) |
| 26 | 1,289 | [1509,2409) |
| 27 or more | 2,409 | None |

Thus for multiplier 19 the four starts at offsets 535 through 538 give a brief return. For multiplier 24 all three interruptions last exactly four starts. The [table proof](Short3000/Marks.lean) gives the greatest successful multiplier before offset 2,409. The [`gaps` theorem](Short3000/Exceptional.lean) identifies all ten transitions from success to temporary failure.

### Why the lag matters

The bounding rectangle of several periods can reach a marked cell beyond the path even when a single period misses it. For this diagonal drift we reuse the [diagonal solver](GapTypes/Table.lean) with the blank replay and the exact hulls of the departure windows. In the part of the quadrant $x\ge -63$, $y\ge101$ beyond the path bound $x-y>-155$, a separate replay finds 710 marked cells at observation. Just nine suffice. A mark with smaller or equal $x$ and larger or equal $y$ can obstruct every sweep that would reach the dominated mark. Lean checks the coverage against the actual tape, then verifies the multiplier ranges using eleven cycles and a bound on all later sweeps.

For the other twelve walks, [`powered`](Short3000/Corridor.lean) gives a shorter proof. Find a region that contains all subsequent departures and their rectangular hulls, remains inside itself after translation and has matching tape after one period from $T$. That agreement propagates to every positive multiple. The finite test `clear_spectrum` checks a quadrant for nonzero drift coordinates and a strip for axial drift. It uses the same snapshot and conflict list as the first-rectangle proof.

## A one-turn comparison

Changing turn 13 of [`LLRLRLLLLRLRLR`](SHORT2500.md) from L to R gives [`LLRLRLLLLRLRRR`](Short3000/RegionLLRLRLLLLRLRRR.lean). The drift changes from $(-2,2)$ to $(2,-2)$ and the period from 220 to 264. The second walk has positional onset 2,909,440, pose onset 2,909,441, observational onset 2,909,442 and first rectangle 2,909,445.

During those last three moves the western edge of the 264-departure window goes from 23 to 24, stays at 24, then reaches 25. The four initial conflicts occupy columns 23 and 24 in rows −106 and −105. The windows contain four, two, two and finally zero conflicts. The region $x\ge25$, $y\le-104$ then works for every multiplier.

[Compare the two walks](Short3000/Neighbour.lean) at the same offset from **their own** observational onsets and the same multiplier of **their own** periods. Only the first walk succeeds at offset 2 with multiplier 1. This is the only time it succeeds alone. The second succeeds alone at offsets 88 through 219 for multiplier 1, 3 through 219 for multipliers 2 through 9 and 3 through 221 for all larger multipliers.

## Scope and verification

The [pilot](Short3000/Pilot.lean) covers seven [candidates](next-3000000.csv) with $2{,}500{,}000<T+p\le2{,}750{,}000$. Six more take the upper bound to three million. The group totals 35,799,143 moves through $T+p$, 4,654 departures across the thirteen base periods and 130 runs of equal hulls. [Seven changes at period boundaries](Short3000/Flexible.lean) account for the entire difference from the bound of 137. Five walks have a rectangle immediately at $T$. Four have distinct positional, pose, observational and rectangle onsets. The longest delay from $T$ is 813 moves, more than two periods of 372, for `LRRLLRLRLLLLLLRL`.

The [spatial periods](Short3000/Profiles.lean) are measured in primitive drift units for the ordered traversal, visit counts, allowed phases and forced sites. The [downstream test](Short3000/Direction.lean) uses the vertical coordinate for vertical drift, so the tested half-plane follows the ant. The two axial walks drop from 2 to 1 at visit counts. The period-372 walk drops from 2 to 1 only at forced sites. The other ten have no reduction.

The [replay generator](generate_short3000.py) splits a particularly slow kernel reduction for the period-264 walk into eight steps of 256 moves. The [local chain](Short3000/Period264Part09.lean) proves the original segment from 1,245,184 to 1,247,232 with the same endpoint snapshots.

Run these commands from this directory with the pinned toolchain. The second command includes the initial seven.

```sh
LEAN_NUM_THREADS=1 python3 -B verify_short3000.py --pilot
LEAN_NUM_THREADS=1 python3 -B verify_short3000.py
```

The [audit](verify_short3000.py) regenerates proposals, builds the Lean proofs, checks theorem axioms and compares typed exports and independent replays. Optional flags are `--atlas /path/to/atlas/data/highways.csv` for the pinned data and shapes, `--decider /path/to/turmite-autoresearch` for the archived test below and `--fresh` for a costly replay of imported proofs.

```lean
import Short3000
open AtlasFrontier.Short3000
#check spectrum
#check downward
#check simultaneous
#check powered
#check LLRLRRLRLLLRR.gaps
#check Neighbour.old_only
#check Neighbour.new_only
#check spatial_reductions
```

## Attribution

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits the Langton’s Ant Project for twelve highway reports, including [rule 6,324](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6324&fields=1023) and [rule 14,868](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14868&fields=1023). For `LLRRLLRLLLRRRRRR` the Atlas names a survey certificate and records an earlier [matching turn cycle](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=196281267&fields=895) for a different rule. These results concern exact rectangle schedules for known Atlas entries.

We build on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). McNamara’s [archived rectangle decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) agreed on 4,430 finite tests across the thirteen rules and their mirrors. These include 936 boundary checks at longer lags for the period-224 walk and 190 longer-lag checks for period 264. See [NOTICE](../../NOTICE.md).
