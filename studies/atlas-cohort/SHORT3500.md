# Moving one R changes the entire rectangle schedule

[Seven blank paths](short3500-verified.csv) · [All-lag proof](Short3500.lean) · [Comparison](Short3500/Compare.lean) · [Audit](verify_short3500.py)

Move the R at turn 8 of `LLRLRRLRLLLRR` to turn 10. The resulting `LLRLRRLLLRLRR` has least period **232**, up from 224, and the drift reverses from $(2,2)$ to $(-2,-2)$. At every offset from the respective observational onsets, the second walk admits **every multiplier available to the first**. For 2,409 consecutive offsets the inclusion is strict. After that the sets agree forever.

## Starts at period 232

[From a blank plane](Short3500/LLRLRRLLLRLRR.lean), positions translate from move 3,241,967, poses from 3,241,968 and observations from $T=3{,}242{,}097$. The first rectangle works at $T$ itself. Here a rectangle means a [translation certificate](LastFailure/Schedule.lean) at a specified start, lag and displacement.

The [complete schedule](Short3500/Exceptional.lean) allows only lags $232m$ and displacements $(-2m,-2m)$ for positive integers $m$. Every start at or after the first success in the table works, except in the given half-open intervals. All times in this table are offsets $i=S-T$.

| Multiplier $m$ | First success | Later failures |
| --- | ---: | --- |
| 1–23 | 0 | None |
| 24 | 0 | [524,566), [756,798) |
| 25 | 0 | [60,102), [292,798) |
| 26 | 798 | [862,928), [988,1030) |
| 27 or more | 1,030 | None |

There are six interruptions. Only two intervals bring simultaneous interruptions at different multipliers. They last 42 starts each, from offsets 524 and 756. Multipliers 24 and 25 are both interrupted then. Larger multipliers are still waiting for a first success. At **3,243,127**, every positive multiplier works and continues to work.

## Which edges matter?

In coordinates $X=-y$, $Y=-x$, each cycle increases both coordinates by two. The high $X$ edge is the physical south edge. The low $Y$ edge is the physical east edge. A separate replay counts 388 marked cells in $X\ge-73$, $Y\ge113$, $X-Y>-175$. [Five suffice](Short3500/Marks.lean). The proof checks the tape against these representatives, then applies the [diagonal solver](GapTypes/Table.lean) to the eight base hulls over five cycles. Every subsequent sweep starts beyond every mark.

At offset 524, the south edge of the 24-period rectangle reaches $y=8$ with its east edge at $x=-117$. This puts the mark $(-117,8)$ exactly at the corner. At offset 566 the east edge moves to $x=-118$, clearing the mark. The next cycle repeats the same geometry at $(-119,6)$. By comparison, the [period-224 walk](SHORT3000.md) uses $X=x$, $Y=y$, so the corresponding edges are east and south, respectively.

## What the comparison proves

The [comparison](Short3500/Compare.lean) scales each walk's own least period and displacement by the same multiplier. It measures offsets from each walk's own first observational translation. The claims concern these matched offsets and multipliers.

* Through offset 1,030, the period-224 walk cannot pass above multiplier 21. The period-232 walk always passes through 23.
* From offset 1,030, the period-232 walk passes every multiplier. Until offset 2,409 the period-224 walk still fails at 27 and above.
* Thus at least two consecutive multipliers separate the sets whenever they differ. For **each** fixed positive multiplier, the period-232 walk also has a strictly earlier first success relative to observation.

## Scope and checks

The [pilot](Short3500/Pilot.lean) takes four [candidates](next-3500000.csv) through 3,250,000 moves. [Three more](Short3500/Rows.lean) take the limit to 3,500,000. The bound is observational onset plus one period. All seven are primitive and flexible. They total 22,478,263 moves, 5,368 departures over one period per walk and 104 runs of equal hulls. Three changes across period boundaries account for the difference from the bound of 107. There are no simultaneous two-edge changes.

For the other six walks, every multiplier works from the first rectangle onwards. The longest delay is 1,327 moves at period 1,968. At period 284 the delay of 728 exceeds two full periods. The [spatial periods](Short3500/Profiles.lean) for ordered traversal, visit counts, allowed phases and forced sites are $(6,3,3,3)$ at period 1,580 and $(6,6,2,2)$ at period 1,968. All five other walks keep the same spatial period across all four tests.

Run in this directory with the pinned Lean toolchain.

```sh
LEAN_NUM_THREADS=1 python3 -B verify_short3500.py --pilot
LEAN_NUM_THREADS=1 python3 -B verify_short3500.py
```

The audit regenerates proposed certificates, builds the proofs, checks theorem axioms and compares typed exports and independent replays. Use `--atlas /path/to/atlas/data/highways.csv` for the pinned clocks and shapes, `--decider /path/to/turmite-autoresearch` for the archived numerical tests and `--fresh` for a costly replay of imported proofs.

```lean
import Short3500
open AtlasFrontier.Short3500
#check spectrum
#check simultaneous
#check LLRLRRLLLRLRR.gaps
#check Compare.inclusion
#check Compare.strict
#check Compare.equal
#check Compare.earlier
#check spatial_reductions
```

## Attribution

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits all seven highway reports to the Langton’s Ant Project. Its entries for [6,708](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6708&fields=1023) and [6,324](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6324&fields=1023) give the two literal words compared here. We build on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). McNamara’s [archived rectangle decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) agreed on 6,334 finite checks across the seven rules and their mirrors, including 432 longer-lag boundary tests at period 232. See [NOTICE](../../NOTICE.md).
