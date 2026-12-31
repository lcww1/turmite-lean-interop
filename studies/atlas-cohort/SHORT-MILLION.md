# Where can a highway change colour without changing its path?

[Diagonal theorem](ShortMillion/Diagonal.lean) · [Visit counts](ShortMillion/Bands.lean) · [Packet theorem](ShortMillion/Profile.lean) · [First nine](ShortMillion/Pilot.lean) · [All 20](short-million-verified.csv) · [331 paths](ShortMillion.lean)

On the primitive highway `LLLLLLRRLRRRRRLL`, the ant's path forces the initial colour of **every cell on sixteen consecutive half-diagonals**. On the two adjacent diagonals there are precisely **105 choices per pair of columns**. These choices can be made independently forever. The distinction holds even for infinite initial colourings.

## A rule in physical coordinates

Start the ant at the origin facing north, with $x$ increasing eastward and $y$ increasing northward. Phase zero means blank. Use the full word as printed, indexing its letters from zero. For a cell $(x,y)$ with $x\ge210$, write $q=x+y$.

| Diagonal $q$ | Permitted initial phases at even $x$ | Permitted initial phases at odd $x$ |
| --- | --- | --- |
| $-33$ through $-18$ | 0 | 0 |
| $-17$ | 0 | 0, 14, 15 |
| $-16$ | 0, 1, 2, 14, 15 | 0, 1, 2, 3, 4, 14, 15 |

Every listed cell is visited. Any valid initial board producing the blank path must obey the table, whatever its other colours. Conversely, if all other cells start blank, every simultaneous choice from these lists produces the full blank path. In an even column and the following odd column the upper two diagonals therefore give $1\cdot5\cdot3\cdot7=105$ choices. The [Lean proof](ShortMillion/Diagonal.lean) gives coverage, necessity and sufficiency separately. The cut at 210 is sufficient. No minimality is claimed.

## How the count follows from the blank walk

The [blank replay](ShortMillion/LLLLLLRRLRRRRRLL.lean) gives onsets 712,769 for position, 712,770 for both pose and observation, and 712,783 for the first and permanent rectangle. The least positional period is 18,996, with displacement $v=(42,-42)$. A shift by $v$ preserves both $q$ and the parity of $x$.

Collect the departures in one period from the observation onset. Two departures are in the same class if their sites differ by an integer multiple of **the full displacement**. On this path a class is determined by $q$ together with $x\bmod42$. Using only $q$ would merge cells with different permitted phases.

Section $i\ge0$ includes one representative of each visited class, in columns $210+42i$ through $251+42i$. The [profile proof](ShortMillion/Profile.lean) checks the frequency table against the period in fourteen slices of three columns. It uses the transient and period bounds to prove that the total number of departures from each chosen cell is exactly the class multiplicity. If this number is $m$, the first $m$ cyclic letters from the proposed phase must agree with those from zero. This is also sufficient because the local departure ranks are then unchanged.

| Diagonals | Visited classes | Departures | Classes with a choice |
| --- | ---: | ---: | ---: |
| −44 through −34 | 164 | 1,355 | 88 |
| −33 through −18 | 672 | 17,242 | 0 |
| −17 and −16 | 84 | 399 | 63 |
| Total | 920 | 18,996 | 151 |

A packet is a vector of initial phases in the fixed [table order](ShortMillion/Frequencies.lean), one entry for each of the 920 classes. The upper two diagonals contribute a factor of $105^{21}$ in a section. Including the lower band, the [exact number of distinct packets](ShortMillion/Count.lean) is

$$9^{25}\,7^{37}\,6^{20}\,5^{33}\,4^8\,3^{28}.$$

This integer has **112 decimal digits**. The count concerns only those section sites. It excludes the transient and cells off the path.

For any infinite sequence of these packets, [`Profile.code`](ShortMillion/Profile.lean) gives a valid board producing the same path. A positive observational lag is available exactly when it equals $18{,}996d$ and the packet sequence eventually repeats at distance $d$. The blank board itself has the stated observational onset.

## One altered diagonal can remove all observational periods

The [explicit example](ShortMillion/Edge.lean) starts with phase one at just the sites

$$(211+42n^2,\ -227-42n^2),\qquad n=0,1,2,\ldots,$$

and phase zero everywhere else. Each marked site has odd $x$ and $x+y=-16$. This board has infinite support. The ant follows the entire blank path, but no positive observational lag works. Indeed, on the sites $(211+42i,-227-42i)$ any sequence of the seven allowed phases gives this path. By [`edge_spectrum`](ShortMillion/Edge.lean), every possible observational lag would force the sequence to be eventually periodic. The unbounded gaps between consecutive squares rule this out. Lean checks the exact support and the absence of observational periods.

## Twenty more proofs from blank

The [fixed roster](next-1000000.csv) orders primitive flexible predictions by the replay length, the observation onset plus one period. Nine fall above 700,000 and through 800,000 moves, then eleven through one million. For each of these 20 paths, there is a successful rectangle of some lag and displacement exactly from the recorded rectangle onset onwards. None has an interruption. The seven missing hull runs are all changes across the period boundary. No new slide changes two edges together.

| Selection | Replay moves | Period departures | Four distinct onsets | Immediate rectangles | Delay > period | Hull runs | Run bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First nine | 6,884,829 | 28,830 | 2 | 3 | 1 | 330 | 333 |
| Next eleven | 9,841,166 | 14,310 | 9 | 1 | 1 | 235 | 239 |
| All 20 | 16,725,995 | 43,140 | 11 | 4 | 2 | 565 | 572 |
| With the previous 307 | 60,732,504 | 380,714 | 167 | 69 | 18 | 6,387 | 6,535 |
| Including four targeted paths | 65,790,133 | 381,442 | 168 | 70 | 18 | 6,411 | 6,563 |

The [piece builder](generate_short700.py) now cuts the period wherever a hull proof changes which visit witnesses an edge. For `LLLRLLLLRLRLRLL`, the 24 runs of identical hulls need 26 proof intervals. The [witness theorems](ShortMillion/Witness.lean) explain both splits. Every window starting at offsets 949 through 1,682 has north face $y=86$, yet no departure in their intersection reaches that face. For offsets 2,090 through 2,355 the same obstruction occurs at the south face $y=64$. Cutting the proofs at 1,475 and 2,171 preserves the count of hull runs.

Delay here starts at observation onset. For `LLRLRLLLRLLLL`, observation first translates 354 moves after position, nearly the entire period of 356. Its rectangle succeeds immediately at observation onset. Across the [combined 331 paths](ShortMillion.lean), 39 wait more than one period from position to first rectangle. Fourteen of these have neither constituent wait longer than a period. The same two previously identified paths have interruptions.

Of the 331 paths, 265 have a class visited just once in a least period. The minimum is two visits on 52 paths, three on nine paths and four on three paths. The two remaining minima are five and ten. This selection cannot estimate prevalence across the Atlas.

## Attribution and verification

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) records these trajectories and their provenance. The Langton’s Ant Project lists the whole-word mirrors of the two examples as [highway 2256](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49471&fields=1023) and [highway 545](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7915&fields=1023). The analysis uses Atharva Jillhewar’s visit classes, Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659) and his [highway decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py). See [NOTICE](../../NOTICE.md) and the [earlier section count](SHORT700.md).

Run from this study directory. The pilot checks nine new paths. The default checks the 20 new certificates and the 327 paths selected by replay length. The combined audit adds the four targeted paths. The final command compares the offline reader with the typed export.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_short_million.py --pilot
python3 -B verify_short_million.py
python3 -B verify_short_million.py --combined
python3 -B verify_sample331.py
```

The verifier regenerates the certificates, compares Lean exports and audits theorem axioms. The optional `--fresh` replays all imported dependencies. Use `--atlas PATH` for the pinned CSV and `--decider PATH` for the archived checker checkout. Both full audits independently recompute diagonal counts and exercise every permitted phase at each class by rotating through nine sections over 978,714 moves.

The same simulation checks both visits to each of the first four marks in the square-index example.

The archived decider agreed on 30,472 tests including whole-word mirrors. The tests cover every start from one move before observation onset through one move after rectangle onset, plus one period after rectangle onset. Each test also checks the replayed endpoint.

```lean
import ShortMillion.Edge
open AtlasFrontier.ShortMillion.Profile
#check coverage
#check diagonal
#check forced
#check paint_iff
#check bands
#check factors
#check count
#check code
#check edge_spectrum
#check support
#check squares
```

The [next roster](next-1300000.csv) proposes nine flexible cases through 1,150,000 moves, then eight more through 1,300,000. The last row remains a separate rigid control.
