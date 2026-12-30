# One interior pair in the next 25 blank paths

[First ten](Short25/Pilot.lean) · [All 25](short25-verified.csv) · [Separate rigid example](rigid25-verified.csv) · [151 short paths](Short25/Flexible.lean) · [153 with the two targeted cases](Short25.lean) · [Audit](verify_short25.py)

Starting from blank, `LLRRRLLRLLLLR` repeats its positions, headings and readings with displacement (−5,−5) every 714 moves from *T = 29,689*. Slide a tight rectangle over 714 departures beginning at *T + 4*. Dropping (−7,−14) lowers the top edge by one. Adding (−12,−19) extends the left edge by one. This is the only one of 16,888 slides across the 25 paths that loses one edge while gaining another. For this path, the first passing rectangle starts at **30,027**, exactly 338 moves after the observations start repeating.

## Why checking one slide suffices for this path

For drift *(u,v)* the [edge identity](Short38/Edges.lean) says that the number of runs of identical rectangles in one period of starts, plus a unit for a changing final slide, plus a unit for every paired slide, equals *1 + 2(|u| + |v|)*. Here that bound is 21 and there are 20 runs. Our [single-pair theorem](Short25/Single.lean) takes a deficit of one and a witnessed interior pair. It proves that the last slide makes no change and the witness is the unique pair. The argument works for any record with the given certified windows.

[The application](Short25/Flexible.lean) locates the pair by checking two neighbouring constant runs. The theorem `slide` gives the departing and arriving sites and both exact hulls. The theorem `counted` covers every slide in every family of tight windows for the 25 words. In particular, the eight changing final slides are all unpaired. Among the [153 flexible paths](Short25.lean), the only paired final slides are still the [two deliberately selected long cases](WRAP-CASES.md). This selection precludes treating the proportion as a population estimate.

## From blank

A flexible path admits valid initial boards following the entire position sequence with any positive multiple of the least position lag as their least observation lag. Another board can follow the same position sequence without ever settling into an observation highway. These boards may have infinite support.

The [numerical roster](next-26.csv) uses the full observation onset *T* plus one period *p*. Each path starts with one north-facing ant. A clock counts physical moves before departure. All 25 selected flexible cases have *25,000 < T + p ≤ 50,000*. We checked the first ten through 35,000 before the remaining fifteen. For these 25 paths the earliest rectangle start is permanent at lag *p* and no alternative lag can give an earlier start. Permanence needs proof, as shown by the [gaps for LLRL](GAP-BLANK.md). Delays in this table count physical moves from *T*.

| Flexible sample | Prefix moves | Four distinct clocks | Zero delay | Delay above p | Runs | Bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First 10 | 299,261 | 7 | 2 | 2 | 175 | 178 |
| Next 15 | 625,362 | 11 | 1 | 3 | 201 | 207 |
| All 25 | 924,623 | 18 | 3 | 5 | 376 | 385 |
| With the previous 126 | 1,930,479 | 77 | 30 | 13 | 2,588 | 2,655 |
| Including the two targeted long paths | 5,919,131 | 77 | 31 | 13 | 2,598 | 2,669 |

* The longest new delay is 1,485 moves for [LRLRLRRLRRRLRRR](Short25/LRLRLRRLRRRLRRR.lean). Its position, pose or relative turn, full observation and rectangle clocks are 28,976, 28,977, 29,229 and 30,714. Its displacement is (7,−17).
* [LLLLRLLLRLLLL](Short25/LLLLRLLLRLLLL.lean) waits exactly one period of 448 moves. It joins `LLRLRLLRRLLLLL` as the only two cases of equality among the 151 short paths.
* [LLLLRLLLRRLRRLLR](Short25/Rigid.lean) is separate. It takes 68,763 moves through *T + p*. Its clocks are 68,550, 68,551, 68,551 and 68,553. The minimum visit count is four and no nonzero rotation agrees on the first four turns. By [the negative phase theorem](Short26/Rigidity.lean) every valid board following the entire path eventually repeats observations with least lag 212 and drift (2,−2). The numerical clocks refer to the blank start alone.

## Reuse and reproduction

Run in `studies/atlas-cohort`. Use `--pilot` for the first ten words, the default for all 25 flexible paths and the separate rigid one, and `--combined` to include the two targeted long paths. The last option imports substantially more proofs.

```sh
export LEAN_NUM_THREADS=2
python3 -B verify_short25.py --pilot
python3 -B verify_short25.py
python3 -B verify_short25.py --combined
lake env leanchecker --verbose Short25
```

The verifier regenerates the certificates and checks proof exports and axioms. The full audit also rejects two premature starts and independently checks every slide of the flexible sample. Use `--fresh` for a kernel replay of imported dependencies. The optional `--atlas PATH` checks the pinned [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv), the source of the trajectories and historical credits. With `--decider CHECKOUT`, the verifier compares Tim McNamara’s [archived translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/) at the base lag for both orientations. All 20,268 comparisons agreed, covering starts from *T − 1* through the first rectangle plus one, and one period after that first rectangle.

```lean
import Short25.Flexible
import Short25.Rigid

open AtlasFrontier.Short25

#check single
#check slide
#check counted
#check whole_period
#check LLLLRLLLRRLRRLLR.clocks
```
