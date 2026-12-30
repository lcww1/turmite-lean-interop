# The same future readings give different rectangle verdicts

[Period-46 proof](Short30/Half.lean) · [Reusable comparison](Short30/Transport.lean) · [30 flexible paths](short30-verified.csv) · [Rigid path](rigid30-verified.csv) · [184-path census](Short30.lean) · [Audit](verify_short30.py)

Start each ant facing north on a blank board. Append one R to the primitive word `LLRRLRLRRLL`. The two ants eventually have **identical future observations after a half-turn and a phase shift**. Yet for 46 consecutive aligned starts only the shorter word passes [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/), even allowing a different positive lag.

## The period-46 comparison

A reading records the departure cell, incoming heading and symbol before the write. The following times count physical moves. *T* is the first start of a translating sequence of full readings. The alignment column gives the two times we compare at offset zero.

| Rule | Drift | Position | Pose and turns | T | Alignment | First rectangle |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [LLRRLRLRRLL](Short38/LLRRLRLRRLL.lean) | (1,1) | 12,246 | 12,247 | 12,247 | 12,275 | 12,280 |
| [LLRRLRLRRLLR](Short30/LLRRLRLRRLLR.lean) | (−1,−1) | 54,888 | 54,889 | 54,889 | 54,889 | 54,940 |

For **every** offset *i ≥ 0*, send the first ant’s cell *(x,y)* to *(−1−x,−9−y)* and reverse its heading. This gives exactly the second ant’s cell and heading, with the same symbol. One step earlier the symbols differ, 6 versus 7. The proof checks the aligned block of 46 readings from two certified blank replays. The [extension theorem](Short30/Transport.lean) uses opposite drifts to propagate equality indefinitely.

For the shorter word a passing rectangle exists exactly at offsets *i ≥ 5*. For the longer word the condition is *i ≥ 51*. The discrepancy therefore lasts one full period, from 5 through 50 inclusive. Both walks eventually pass.

**Scope of the conclusion.** The theorem `Period46.no_future_test` rules out a half-turn-invariant predicate of the entire future reading sequence that decides rectangle success at the current start, even when restricted to primitive blank walks translating with period 46. Such a predicate has no access to the rule, the earlier history or unread cells.

## What the rectangle sees

At offset 5 the tight hulls of the next 46 departures are 6 by 5. The independent replay finds 22 distinct departure cells in each. Here north is up, `*` marks a departure, `.` a cell without a departure in the block and `X` a conflict on the longer walk.

```text
12,280       54,894
.****.       ****XX
.****.       .*****
*****.       .*****
*****.       .****.
..****       .****.
```

Lean proves the tight hulls and identifies exactly two conflicts inside the second hull. At (−16,−11) and (−15,−11) the symbol differs from the symbol one period later at its translated cell. Those conflicts persist and the second ant never reads either site from *T* onwards. McNamara’s [exact-footprint discussion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) explains the effect of including unread cells. Here the comparison uses two different primitive rules with the same aligned readings.

## The next 30 flexible paths

We used the [preselected roster](next-31.csv) and checked the [first 11](Short30/Pilot.lean) through *T + p = 60,000* before the next 19 through 100,000. Here *p* denotes the least position lag. Each proof supplies the four exact blank clocks and the whole passing interval at lag *p*. The [lag argument](Short62/Spectrum.lean) also rules out any earlier success at another lag. A flexible path admits other valid initial boards following its entire position sequence with different observation behaviour.

| Flexible sample | Prefix moves | Periods summed | Four distinct clocks | Rectangle at T | Delay above p | Runs | Bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 11 | 620,690 | 12,980 | 6 | 3 | 1 | 227 | 235 |
| Next 19 | 1,475,757 | 30,188 | 12 | 3 | 0 | 352 | 359 |
| All 30 | 2,096,447 | 43,168 | 18 | 6 | 1 | 579 | 594 |
| With the previous 151 | 4,026,926 | 136,260 | 95 | 36 | 14 | 3,167 | 3,249 |
| Including the three targeted paths | 8,575,826 | 136,660 | 96 | 37 | 14 | 3,182 | 3,268 |

The [30-path theorem](Short30/Flexible.lean) locates every simultaneous edge loss and gain. It reuses the [single-pair theorem](Short25/Single.lean). Of 43,168 slides, exactly two are paired. One occurs at offset 4 for the new period-46 rule, the only new delay exceeding a period. The other occurs at offset 962 for [LLRRRLRRRLRLLLL](Short30/LLRRRLRRRLRLLLL.lean), whose period is 8,544. Its delay of 8,418 moves, from 72,872 to 81,290, is the longest among the new paths. Thirteen other slides change the hull across a period boundary. These 13 and the two paired slides account for the difference between 594 and 579 runs.

The [184-path census](Short30.lean) adds two [joint wraps](WRAP-CASES.md) and the [earlier targeted return](Sample154.lean). Only those two wraps have paired final slides. These are counts for a deliberately selected sample.

The [separate rigid word](Short30/Rigid.lean) `LLLLLRLRRLLRLLR` has minimum visit count 5. No nonzero rotation agrees on the first five turns. Every valid initial board tracing the entire blank path eventually repeats observations with least lag 256 and drift (2,2). Its blank clocks are 244,644, 244,645, 244,646 and 244,646. This path takes 244,902 moves through *T + p* and is excluded from the flexible counts.

## Reuse and reproduction

Import just the two-walk comparison from this study.

```lean
import Short30.Half

open AtlasFrontier.Short30

#check extend_half
#check Period46.aligned
#check Period46.disagreement
#check Period46.no_future_test
#check Period46.hidden
#check Period46.unread
```

In `studies/atlas-cohort` run the pilot, default audit or extended audit as needed. The full audit includes large-period kernel reductions.

```sh
export LEAN_NUM_THREADS=2
python3 -B verify_short30.py --pilot
python3 -B verify_short30.py
python3 -B verify_short30.py --combined
lake env leanchecker --verbose Short30
```

Pass `--atlas PATH` for the pinned [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv), the source of the roster and historical credits. Use `--fresh` for kernel replay including dependencies. With `--decider CHECKOUT` the verifier also runs McNamara’s archived code at the base lag in both orientations. All 26,342 comparisons for the 31 new paths agreed, plus 108 for the older period-46 path. In particular, both rules were tested at every aligned offset from −1 through 52.
