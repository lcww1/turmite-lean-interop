# A temporary run of rectangles and two distinct release times

[Full spectrum](Short2500/Gap.lean) · [Blank trajectories](short2500-verified.csv) · [400-path comparison](Short2500.lean) · [Spatial periods](spatial400.csv)

The walk for `LLRLRLLLLRLRLR` has a rectangle for **86 consecutive starting times**, loses it for **132 moves**, then has one forever. Waiting two more moves guarantees a rectangle for every positive multiple of the least lag. The difference comes from two marked cells at different heights.

## Which rectangles exist?

The [replay](Short2500/LLRLRLLLLRLRLR.lean) starts from the blank plane. It certifies the first positional translation at 2,261,477, the first pose and turn translation at 2,261,478, and the first translation of observations at 2,261,509. The least position period is 220 and the drift is $(-2,2)$.

For lag $220m$ with $m>0$, the displacement must be $(-2m,2m)$. The following table gives **all** successful starts, including the endpoints of finite intervals. Other lags and displacements never work.

| Multiplier $m$ | Early successful starts | Every start from |
| --- | --- | ---: |
| 1 | 2,261,511 through 2,261,596 | 2,261,729 |
| 2 through 9 | None | 2,261,729 |
| 10 or more | None | 2,261,731 |

Thus the first success, permanent availability at some lag and simultaneous availability at all admissible lags occur at three different times. The first success is only two moves after observation. The first permanent success is one full period after observation. Our census records the first success.

[The proof](Short2500/Gap.lean) first uses the positional and observational boundaries and the lag reduction in [Gap328](Gap328/Classification.lean) to classify availability at any lag. It then applies the [diagonal solver](GapTypes/Table.lean) to the verified entrance and all eight departure hulls. Here the signed coordinates are $X=y$, $Y=-x$. Each increases by two per period. The checked quadrant starts at $X=28$, $Y=80$. Its relevant marked cells have two extremal representatives.

* At offset 88 the upper edge reaches $y=36$. The mark at $(-80,36)$ blocks lag 220 while the low edge in $Y$ is still 80. Translating by one more period puts the mark behind that edge.
* At offset 220 the low edge is 81 and the height for multiplier $m$ is $36+2(m-1)$. The mark at $(-81,53)$ lies beyond height 52 for multiplier nine but within height 54 for ten. Two moves later the low edge advances to 82.

For any offset $i+220k$ from observation with $0\le i<220$ and $i+220k\ge2$, let $H_i$ and $L_i$ be the highest $X$ and lowest $Y$ of the 220 departures starting at phase $i$. For multiplier $m$ put $H=H_i+2k+2(m-1)$ and $L=L_i+2k$. The theorem `two_marks` gives an equivalent test

$$
(H<36 \lor L>80)\;\land\;(H<53 \lor L>81).
$$

Why are these two comparisons enough? The lowest $Y$ is at least 80, so even one further translation raises it to at least 82. Both marks then lie below the sweep. The reusable lemma `reached_once` proves this reduction whenever a single translation takes a lower edge beyond the mark under consideration.

The theorem `witnesses` checks what happens if either mark is omitted from the obstruction test on the specified fixed window. This comparison leaves the actual trajectory unchanged. The theorem `spectrum` handles every start and every positive lag on the original walk.

## Fifteen more walks from blank

Of the [17 candidates](next-2500000.csv) in the new range, this study treats the 15 with periods at most 3,400. Periods 66,742 and 790,488 are tracked separately. The [first seven](Short2500/Pilot.lean) cost at most 2,200,000 physical moves each. The [next eight](Short2500/Rows.lean) cost at most 2,500,000. The budget includes the transient through the observational onset and one further period.

| Group | Moves | Immediate passes | Four distinct onsets | Box runs | Changing wraps | Paired slides |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| New 15 | 33,910,205 | 2 | 11 | 304 | 6 | 1 |
| Selected 396 | 173,375,521 | 83 | 204 | 8,320 | 158 | 22 |
| With four targeted walks | 178,433,150 | 84 | 205 | 8,344 | 160 | 24 |

For the new walk `LRRRRLRRRLLRR`, [the only paired slide](Short2500/Flexible.lean) occurs at phase 16, clock 2,283,800. The window loses and gains a necessary cell at once. The first passing window arrives 48 moves later. All 15 walks have an exact classification of successful starts at some lag. Adding them to the previous 385 gives [exactly three interrupted walks](Short2500.lean).

One new walk, `LRLRLRRLLRLLRLLR`, waits 1,200 moves from positional to observational onset and another 1,173 to its first rectangle. Each wait exceeds half its 1,234-move period. This happens seven times in the 400-path sample. For 48 walks the two waits together exceed a full period. In 18 cases neither wait alone exceeds it.

## Spatial obstructions

The [new profiles](Short2500/Profiles.lean) give all four spatial periods on each walk. Only `LLRRLLRRLLRLLLL` has a strict reduction, from 2 to 1 at the count stage. The [numerical comparison](spatial400.csv) over all 400 walks finds 347 unchanged, 23 with a strict first step, 12 with a strict second step and 18 with a strict third step.

The [period-3,400 proof](Short2500/Trial.lean) also discharges a conditional count comparison from [the previous screen](SHORT2000.md). Along $(-2,1)$ the drift spans eight units. The counts for the class of $(0,34)$ and its translate by four units are 1 and 10. Every proper positive divisor of eight divides four. None can preserve counts. This leaves 21 of the 85 count tests without a direct blank proof or a prepared entrance in these two studies.

[Additional](Short2500/Additional.lean) accepts a list of new proved plans. It checks the literal rule, displacement, step and span before transferring the count obstruction between plans. The starting times need not coincide. Applied to all 400 entries, it gives a [proof against three simultaneous strict reductions](Short2500.lean). This covers every direction in this sample, including vertical drifts. It makes no assertion about rules outside the sample.

## Reproduction

Run these commands in this directory with the pinned Lean toolchain. On a memory-constrained machine set `LEAN_NUM_THREADS=1`.

```sh
python3 -B verify_short2500.py --pilot
python3 -B verify_short2500.py --combined
python3 -B scan_spatial400.py > measured400.csv
```

The combined audit regenerates every replay proposal, compares typed exports, checks theorem axioms and simulates the walks independently. Use `--atlas /path/to/atlas/data/highways.csv` for the pinned onset and geometry checks, `--decider /path/to/turmite-autoresearch` for the archived rectangle comparison and `--fresh` for a costly replay of the full dependency tree.

```lean
import Short2500
open AtlasFrontier.Short2500
#check reached_once
#check LLRLRLLLLRLRLR.two_marks
#check LLRLRLLLLRLRLR.spectrum
#check LLRLRLLLLRLRLR.permanent
#check LLRLRLLLLRLRLR.common
#check before_pass
#check bound_counts
#check spatial
#check fresh_append
```

The [next standard group](next-3000000.csv) contains seven candidates through 2,750,000 moves and six more through 3,000,000. The one-turn neighbour `LLRLRLLLLRLRRR` is especially interesting. The scan predicts the opposite drift $(2,-2)$, period 264, and uninterrupted availability three moves after observation. These predictions still require proofs.

## Attribution

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits all 15 highway discoveries to the Langton’s Ant Project. The interrupted walk is [Langton’s Ant Project · 10772](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10772&fields=1023). We build on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). McNamara’s [archived rectangle decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) supplies the independent numerical test. All 11,672 tests agreed, including each of the 15 rules and its mirror. For the interrupted walk we test all offsets from −1 through 223 at the base lag and selected starts at multipliers 2, 9, 10, 11 and 23. See [NOTICE](../../NOTICE.md).
