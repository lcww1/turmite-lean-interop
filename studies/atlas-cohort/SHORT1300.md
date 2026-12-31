# How far apart are the repeats of a highway’s colour constraints?

[Spatial theorem](Short1300/Transfer.lean) · [Short counterexamples](Short1300/Strict.lean) · [Oblique path](Short1300/Oblique.lean) · [Diagonal path](Short1300/Diagonal.lean) · [First nine](Short1300/Pilot.lean) · [All 17 new paths](short1300-verified.csv) · [348 paths](Short1300.lean)

On the primitive rule `LLLLLRRRRRRRLL` the ant moves by $(-60,60)$ per least positional period. The set of cells forced to start blank repeats after only $(-20,20)$. On `LRLRLRLRRRRRRRLR` the forced cells need the whole displacement $(24,78)$. The distinction concerns the restrictions imposed on a board by a given walk. A board obeying those restrictions can itself be aperiodic.

## Four spatial periods

Start at the origin facing north, with east and north positive. Number the phases of the printed word from zero. Compare all valid initial boards that give the **entire position sequence** of the blank board. The boards can have infinite support.

Write the least positional displacement as $v=dg$ with $g$ primitive and $d>0$. The numbers below are in units of $g$, so one unit can cross several columns. A spatial period holds if shifting by that many units preserves the indicated feature at **every** site far enough downstream. We use a half-plane bounded by a vertical line. The listed examples all have nonzero horizontal drift.

| Rule | Least positional period in moves | One unit $g$ | Ordered displacement $d$ | Visit counts | Allowed phases | Forced sites |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| `LRLRLRLRRRRRRRLR` | 27,528 | $(4,13)$ | 6 | 6 | 6 | 6 |
| `LLLLLRRRRRRRLL` | 28,224 | $(-1,1)$ | 60 | 20 | 20 | 20 |
| `LRLRRLRR` | 120 | $(1,1)$ | 2 | 2 | 1 | 1 |
| `LLLLLRLRLRL` | 196 | $(-1,-1)$ | 2 | 2 | 2 | 1 |
| `LRRRLLRLRLLLRRRR` | 112 | $(-1,1)$ | 2 | 2 | 2 | 1 |

In every row, the permitted shifts are exactly the multiples of the entry in each of the last three columns. Thus each step from the ordered displacement to the forced set can be strict. The strict steps occur in different examples.

**Why the implications hold.** Collect one translating period of departures and group its sites modulo the *full* displacement $v$. A sufficiently late cell receives the multiplicity $m$ of its class, with zero for an absent class. The initial phases that preserve the walk are exactly those whose next $m$ cyclic letters match the opening $m$ letters. All phases are possible at an unvisited site. A cell is forced when its only possible phase is zero. Thus a shift preserving counts preserves the phase sets, and one preserving phase sets preserves the forced set.

The reusable [transfer theorem](Short1300/Transfer.lean) also proves necessity. A failed comparison in the quotient persists arbitrarily far downstream by adding whole displacements to both cells. The equivalences `visits_iff`, `palette_iff` and `period_iff` apply to translating blank walks with horizontal drift and a proposed shift direction pointing to the same side. They use [the sitewise criterion](Short1300/Mask.lean) and [the existence of a late section](Short508/Sections.lean). Divisibility follows since the shifts preserving a feature on the quotient form a subgroup of the cyclic group of order $d$.

## Two long walks

| Rule | Position onset | Pose onset | Observation onset | First and permanent rectangle |
| --- | ---: | ---: | ---: | ---: |
| `LRLRLRLRRRRRRRLR` | 1,098,998 | 1,098,999 | 1,099,006 | 1,099,360 |
| `LLLLLRRRRRRRLL` | 1,174,492 | 1,174,493 | 1,174,838 | 1,174,838 |

**Oblique.** The [27,528-step walk](Short1300/Oblique.lean) visits 3,890 drift classes. Nine visits force phase zero. Of these classes 1,297 are forced and 2,593 allow a choice. The following six consecutive sites on $13x-4y=165$ distinguish the full period. Use $(1,-38)+j(4,13)$ for $0\le j<6$, translated by any whole number of displacements from nine onward.

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Visits | 1 | 6 | 7 | 8 | 9 | 4 |
| Forced | No | No | No | No | Yes | No |

The [residue proof](Short1300/ObliquePattern.lean) detects every shift that fails to preserve that one forced site. The complete count and phase tables repeat after six units. A section of 24 columns, beginning at $216+24i$ for $i\ge0$, allows exactly $5^{376}4^{492}3^{476}2^{1249}$ different vectors of initial phases on its visited sites. This is a [1,163-digit integer](Short1300/ObliqueCount.lean).

**Diagonal.** On the [28,224-step walk](Short1300/Diagonal.lean), six visits suffice. The 1,257 classes comprise 1,068 forced and 189 flexible classes. The [frequency table consists of three translated copies](Short1300/DiagonalPattern.lean) of 419 rows each. For $x\le-241$ on $x+y=60$, the cells with $x\equiv0\pmod{20}$ receive five visits. They alone are flexible on that half-line. This singles out the 20-unit shift. The [packet count](Short1300/DiagonalCount.lean) on a section of 60 columns, from $-300-60i$ through $-241-60i$, is the 129-digit cube

$$\left(7^9 6^9 5^{19}4^{21}3^5\right)^3.$$

The column cuts are sufficient. We do not claim they are earliest. A packet is a vector on visited sites in the order of the appropriate table. The proof checks that expanding the table reproduces exactly the multiset of departure keys in the certified walk. Both `code` theorems allow arbitrary sequences of packets on successive sections. A positive observational lag is possible exactly when it is $p$ times an eventual period of that sequence, where $p$ is the least positional period. A threefold spatial repetition of the allowed phase sets does not divide the temporal period by three.

## Where the implications are strict

The [short examples](Short1300/Strict.lean) reuse three earlier blank certificates. On `LRLRRLRR`, the counts on $y-x=9$ alternate between seven and four. Both force phase zero. Indeed, the allowed phases depend only on $y-x$, with phases 0, 2 and 5 on diagonals 7 and 17, phase zero alone on the nine diagonals between them and all phases elsewhere.

For `LLLLLRLRLRL`, every sufficiently late cell on $-5\le y-x\le3$ is visited. The forced strip is exactly $-3\le y-x\le2$. Along $y-x=3$ **both parities are visited and flexible**. At even $x$ one may use 0, 1 or 10. At odd $x$ phase 2 also works. A one-unit shift preserves the forced strip while changing the allowed phase sets.

For `LRRRLLRLRLLLRRRR`, the forced strip is $-2\le x+y\le1$. On $x+y=-4$, even columns are unvisited and odd columns have one departure. Phase 1 separates them. This second mechanism explains why the theorem includes absent classes.

## The 348-path sample

The [first nine](Short1300/Pilot.lean) and [next eight](Short1300/Rows.lean) add 19,410,841 moves of replay from blank. All 17 are primitive and flexible. Three pass the rectangle test immediately at observation onset. The other 14 have a total wait of 10,248 moves. The longest is 4,957 moves for `LLLRRRLLRRRLRRR`. Each first pass is permanent. Five period boundaries change the bounding rectangle. No new slide moves two sides at once.

The [344 paths selected by replay length](Short1300/Flexible.lean) and the same four targeted paths give [348 verified records](Short1300.lean), with 73 immediate passes, 7,123 runs of constant rectangle, 136 changing period boundaries and 21 paired slides. The two previously known interruptions remain the only ones in this sample.

A separate [computational comparison](scan_spatial348.py) replays the 348 words from blank and compares the finite spatial periods. In [the output](spatial348.csv), 17 rows have a shorter multiplicity period than the ordered displacement, 10 have a shorter phase-set period than multiplicity period, and 17 have a shorter forced-set period than phase-set period. The undirected edge drawing has a shorter period than the phase sets in eight cases and a longer one in eight. These comparisons are computational for the full sample. The five rows in the first table have Lean proofs for the three site features. The sample is selected and supplies no estimate of prevalence in the Atlas.

In that CSV, `period` is the temporal period in moves. From `ordered` through `multiplicity`, the columns are in units of $g$. Here `positions` records the period of the set of sites with at least one departure, ignoring their visit counts. `classes` and `nforced` count visited and forced classes modulo $v$.

## Checking large board literals

Some checkpoints contain over 100,000 hexadecimal digits. The [generator](generate_short1300.py) offers `packed(digits,width)` for these numbers. Pass the digits without a `0x` prefix. With `width=None` this emits an ordinary numeral. With `width=4096` it splits long numerals in half recursively, using Lean’s built-in `nat_lit` for each leaf. If the lower half has $n$ digits the expression is `(hi <<< (4*n)) + lo`. Counting leading zeroes in $n$ preserves the place values. The kernel reduces this arithmetic while checking the same exact `Frame.certify` statements. No external evaluator supplies proof terms. The 7,216- and 27,528-step records use this option.

Run `python3 -B benchmark_short1300.py` for a [small benchmark](benchmark_short1300.py). In a single run on a busy M2 MacBook Air with 16 GB RAM and Lean 4.37.1, one Lean thread checked four snapshots of 139,876 hex digits each from the 7,216-step record.

| Numerals | CPU seconds | Elapsed seconds |
| --- | ---: | ---: |
| Ordinary hexadecimal | 44.87 | 56.98 |
| One raw `nat_lit` per board | 5.91 | 6.82 |
| Raw chunks of at most 4,096 digits | 1.04 | 1.18 |

These timings cover Lean startup, the four definitions and checks of their low 16 bits. They exclude data generation and simulation. A separate `decide +kernel` check proved **full equality** between the balanced and ordinary values for all four snapshots and five boundary cases, including an odd split and a lower half of zeroes. It took 45.53 CPU seconds. This measures a cost of reading large numerals. It gives no speedup estimate for a whole replay.

## Credit and reproduction

All five paths were reported previously. The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits the Langton’s Ant Project records [49,066](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49066&fields=1023), [12,319](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12319&fields=1023) (whole-word mirror), [218](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=218&fields=895), [1,375](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1375&fields=895) and [61,774](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61774&fields=1023). Tim McNamara’s [decider results](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L153) include the mirrored period-120 rule and the [period-196 rule](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L1419).

The [Atlas drawing catalogue](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/shapes.csv) already gives the two long paths’ shortest **undirected edge** repeats. The site results build on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). See [NOTICE](../../NOTICE.md) and [the earlier diagonal example](SHORT-MILLION.md).

For a smaller entry point, `lake build Short1300.Strict` checks the transfer theorem and the three short examples independently of the 17 new long replays. Use `import Short1300.Transfer` for only the reusable argument.

Run from this study directory.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_short1300.py --pilot
python3 -B verify_short1300.py
python3 -B verify_short1300.py --combined
python3 -B verify_sample348.py
python3 -B scan_spatial348.py | cmp - spatial348.csv
```

The first three commands regenerate the sources and check the theorem axioms and exported rows. The default covers the new 17 and the 344-path census. The combined audit includes the four targeted rows. The fourth checks every field of the reader against Lean. The last independently replays all paths and recomputes spatial periods. Pass `--atlas PATH` to the certificate verifier for the pinned `highways.csv`, or to the spatial scanner for the Atlas `data` directory. The certificate verifier accepts `--fresh` for full dependency replay and `--decider PATH` for the archived [McNamara checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) checkout.

The [generator](generate_short1300.py) uses ordinary `Frame.certify` proofs at fixed checkpoints and at the observation and position boundaries. For the 7,216-, 27,528- and 28,224-step periods it places individual groups of these proofs in separate modules. [Replay](Short1300/ObliqueReplay.lean) then joins the segments in order, starting from the blank state. To bound memory during the second pass, [the departure proof](Short1300/ObliqueTrace.lean) also works between checkpoints. [Path.append](Short1300/Join.lean) proves the concatenation rule. Lean checks the concatenated list against the one used for the rectangle and frequency proofs. The 374 × 374 frame for `LLLRRRLLRRRLRRR` uses 2,048 moves between regular checkpoints to keep its generated source under 100 MiB. The other 16 use 1,024.

Both full audits exercise each permitted phase on consecutive sections of the two long paths. The independent tests compare the blank walk for 1,539,454 and 1,569,974 moves respectively. The archived decider agreed on all 20,632 tests including whole-word mirrors, from one move before observation onset to one after first rectangle onset and again one period after that onset.

```lean
import Short1300
open AtlasFrontier.Short1300
#check Mask.transfer
#check Mask.visits_iff
#check Mask.palette_iff
#check Mask.period_iff
#check TwoPalettes.physical
#check OnePalette.visits
#check Oblique.period
#check Diagonal.visit_period
#check Diagonal.code
```

The [next roster](next-1600000.csv) proposes ten flexible cases through 1,450,000 moves and ten more through 1,600,000. The final row remains a separate rigid control.
