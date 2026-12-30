# One failed interval after first success in 200 blank paths

[First seven](Short16/Pilot.lean) · [All sixteen](short16-verified.csv) · [Separate rigid case](rigid16-verified.csv) · [197 short paths](Short16/Flexible.lean) · [200-path theorem](Short16.lean) · [Same-length comparison](Short16/Period46.lean) · [Audit](verify_short16.py)

At any proposed start, ask whether **some positive lag** passes [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). Among these 200 primitive flexible paths from blank, exactly one admits a successful start followed by a failure.

For [LLRRRLRLRRLLLR](Short16/Gap.lean), full observations translate from time 101,300 with period 726 and drift (−5,−5). The first successful start is **101,327**. The next 173 starts pass too. All 512 starts from 101,501 to 102,012 inclusive fail, even allowing other lags. Every start from **102,013** onward passes. The [multiplier schedules](Gap726/Intervals.lean) address a different question, fixing each lag in turn. A gap at a fixed larger lag can disappear when one allows a shorter lag.

The [new entry type](Short16/Entry.lean) carries a proof of success at the first rectangle time, alongside a lower bound for every positive lag. This lets us reuse the earlier proofs of permanence and include a genuine interruption. In the [export](short16-verified.csv), `rectangle` always denotes the **first** success and `delay` counts moves to that success from observation onset. The interrupted path has delay 27. Its permanent interval starts 713 moves after observation onset.

## How much can future readings tell us?

The [previous comparison](SHORT30.md) used two different alphabet sizes. Now append either L or R to `LLRRLRLRRLL`. Both resulting rules are primitive, use 12 symbols and have identical first eleven turns.

| Blank rule | Drift in 46 moves | Observation onset | Compare from | First rectangle |
| --- | --- | ---: | ---: | ---: |
| [LLRRLRLRRLLL](Short16/LLRRLRLRRLLL.lean) | (1,1) | 122,448 | 122,477 | 122,482 |
| [LLRRLRLRRLLR](Short30/LLRRLRLRRLLR.lean) | (−1,−1) | 54,889 | 54,889 | 54,940 |

At each nonnegative offset from the two comparison times, turn the first reading halfway around the lattice point (2,9). The cell *(x,y)* becomes *(4−x,18−y)*, the heading reverses and the symbol stays the same. Lean proves the resulting reading equals the second ant’s reading **forever**. The preceding symbols are 6 and 7. Neither aligned tail ever reads symbol 11, which selects the only turn on which the rules differ.

A rectangle exists from offset 5 on the L path and from offset 51 on the R path. At offset 5, the tight 6-by-5 hull on the L path has no symbol conflicts. The rotated hull on the R path has two, at (−16,−11) and (−15,−11). These sites remain [unread](Short30/Half.lean). See also McNamara’s [discussion of the exact departure footprint](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/).

The [impossibility theorem](Short16/Period46.lean) rules out a test that uses only the entire future reading sequence, is invariant under this one rotation, and correctly decides rectangle success at the current start for both paths. Even the alphabet size and common prefix can be fixed. A test that also receives the final rule letter or the earlier history has more information.

## The next sixteen

The [roster](next-17.csv) selects by *T + p*, the observation onset plus one least position period. We checked seven paths through 105,000 before the remaining nine through 125,000. Each clock counts moves from a north-facing start on a blank board. The clocks are position, pose or relative turn, full observation, and first rectangle.

| Flexible sample | Prefix moves | Periods summed | Four distinct clocks | Rectangle at T | Delay above p | Runs | Bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 7 | 720,963 | 5,646 | 6 | 0 | 0 | 110 | 115 |
| Next 9 | 1,044,590 | 12,158 | 4 | 3 | 0 | 195 | 201 |
| All 16 | 1,765,553 | 17,804 | 10 | 3 | 0 | 305 | 316 |
| With the previous 181 | 5,792,479 | 154,064 | 105 | 39 | 14 | 3,472 | 3,565 |
| Including the three targeted paths | 10,341,379 | 154,464 | 106 | 40 | 14 | 3,487 | 3,584 |

The longest new wait is 932 moves for [LLLLLRRRRRLLL](Short16/LLLLLRRRRRLLL.lean). Of 17,804 slides of one-period departure rectangles, [four lose and gain an edge together](Short16/Pairs.lean). They occur at offset 4 for `LLRRRLLRLLLRL`, offsets 12 and 224 for `LLRRLLRRRLLLLRL`, and offset 33 for `LLRRLRLRRLLL`. A [two-pair lemma](Short16/Two.lean) proves uniqueness of the two changes of this kind in the middle example. These four slides and seven changing period boundaries account for the difference between 316 and 305 runs.

The 200 include [two deliberately selected paired final slides](WRAP-CASES.md) and [one targeted return](Sample154.lean). Counts refer to this sample alone. The [separate rigid word](Short16/Rigid.lean) `LRRLRLRLLLRLRLR` takes 817,855 moves through *T + p*. Its minimum visit count is three, and no nonzero rotation agrees on the first three letters. Every valid board following the entire blank path eventually repeats observations with least lag 92 and drift (2,0). The blank clocks are 817,761, 817,762, 817,763 and 817,763.

## Reproduction

Run in `studies/atlas-cohort`. The pilot checks seven paths. The default checks all sixteen and the rigid path. The extended audit includes the 200-path result.

```sh
export LEAN_NUM_THREADS=2
python3 -B verify_short16.py --pilot
python3 -B verify_short16.py
python3 -B verify_short16.py --combined
lake env leanchecker --verbose Short16
```

Use `--atlas PATH` to check the pinned [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv), the source for trajectory data and historical credits. Use `--fresh` for kernel replay including dependencies. With `--decider CHECKOUT`, McNamara’s archived checker agreed on 7,370 base-lag comparisons for the new paths, including the whole interruption, and 198 additional comparisons completing the aligned period-46 example. Both orientations were tested.

```lean
import Short16

open AtlasFrontier.Short16

#check Entry.clocks
#check passing
#check only_gap
#check Period46.aligned
#check Period46.unseen
#check Period46.no_future_test
```
