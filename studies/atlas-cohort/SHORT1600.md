# Two spatial periods can shrink on the same primitive walk

[LLRL proof](Short1600/Pairs.lean) · [Its diagonals](Short1600/Stripe.lean) · [General theorem](Short1600/Ladder.lean) · [20 new profiles](Short1600/Profiles.lean) · [Blank replay results](short1600-verified.csv) · [368 paths](Short1600.lean)

For `LLRL`, a shift by $(4,4)$ takes the ordered path to its next repeat. Visit counts already repeat after $(2,2)$. The set of initial phases compatible with the walk repeats after just $(1,1)$. Lean proves both strict reductions together, starting from the blank board.

The earlier [three separate examples](SHORT1300.md) leave open whether **all three** reductions can occur together. We found no such case among the 4,880 entries of the pinned Atlas. This question remains open beyond the scan.

## What repeats on LLRL?

Start at the origin, north first, with positive $x$ east and positive $y$ north. A phase is a zero-based index in the printed turn word. For each cell, ask which initial phases occur on some valid board giving the entire blank position sequence. Boards of infinite support are allowed. A site is forced if only phase zero is possible.

The [existing blank proof](LastFailure/Classification.lean) gives the least positive position period of 384 moves and displacement $(4,4)$. The [new diagonal theorem](Short1600/Stripe.lean) applies at every cell sufficiently far east, with a single cutoff for all heights. Write $r=y-x$.

| Diagonal $r$ | Visits at even $x$ | Visits at odd $x$ | Allowed phases |
| --- | ---: | ---: | --- |
| 91 | 1 | 1 | 0, 1, 3 |
| 92–94 | 3, 7, 11 respectively | 3, 7, 11 respectively | 0 |
| 95 | 16 | 17 | 0 |
| 96 | 17 | 20 | 0 |
| 97 | 14 | 12 | 0 |
| 98 | 12 | 9 | 0 |
| 99 | 8 | 9 | 0 |
| 100 | 5 | 5 | 0 |
| 101 | 2 | 2 | 0, 3 |
| All others | 0 | 0 | 0, 1, 2, 3 |

On diagonal 95 the counts alternate between 16 and 17. Either count forces the initial phase to be zero. Indeed the first three turns `LLR` already distinguish phase zero from every other rotation. This explains why a unit diagonal shift preserves every phase set although it changes visit counts. The forced cells occupy exactly nine diagonals, from 92 through 100.

## From one translating block to all spatial shifts

Write $v=dg$ for the displacement over a least positional period, with $g$ the primitive direction of motion. A positive ordered shift $ng$ is possible if some positive time lag translates the entire tail by $ng$. The other three tests compare all cells in a sufficiently late half-plane, using the same direction $g$. The theorems use nonzero horizontal drift.

[Stages](Short1600/Ladder.lean) gives four exact divisibility tests. A shift of $n$ units works precisely when the corresponding entry divides $n$. Write $d,a,b,c$ for the ordered path, visit counts, phase sets and forced sites respectively. Then $c$ divides $b$, $b$ divides $a$ and $a$ divides $d$. The first period uses [Plan.multiples](../../TurmiteInterop/PathSpectrum.lean). The other three use the [transfer theorem](Short1300/Transfer.lean).

[Spatial.from_table](Short1600/Spatial.lean) proves a proposed shift works everywhere. Group departures modulo the full displacement and assign each group a feature of its multiplicity. Check only groups whose feature differs from the value at zero visits. This matters for forced sites because an unforced visited class can shift into an unvisited one. An unchecked class cannot map into a checked one, since iterating the shift eventually returns to the original class.

[Spatial.characterize](Short1600/Spatial.lean) proves minimality. For a proposed period $m$, the generator supplies one conflicting class for each shift $m/q$ with $q$ a prime divisor of $m$. Lean checks directly that the multiples of every nonzero residue modulo $m$ meet the supplied set. The proof also accepts other sufficient sets of tests. Neither primality nor a Python search result has to be trusted.

## The Atlas comparison

[Ten entries](spatial-pairs.csv) have two strict reductions, including eight primitive spellings. Here is the status of the eight Lean theorems. An entrance means that the blank orbit reaches the exact prepared zone at the specified time. Each named module states its own hypothesis as `Hit` when one is needed.

| Primitive word | $d,a,b,c$ | Evidence for the spatial result |
| --- | --- | --- |
| [LLRL](Short1600/SitesLLRL.lean) | 4, 2, 1, 1 | From blank |
| [LLLRLRRLRLRLLLLL](Short1600/SitesLLLRLRRLRLRLLLLL.lean) | 4, 2, 1, 1 | Conditional on entrance |
| [LLRRRLLLRLLR](Short1600/SitesLLRRRLLLRLLR.lean) | 6, 3, 3, 1 | Conditional on entrance |
| [LLLRLLLLRLLLLLRL](Short1600/SitesLLLRLLLLRLLLLLRL.lean) | 4, 2, 2, 1 | Conditional on entrance |
| [LRLLRLLLLLLLLLRL](Short1600/SitesLRLLRLLLLLLLLLRL.lean) | 6, 3, 3, 1 | Conditional on entrance |
| [LLLRLRRLLLLRRLRL](Short1600/SitesLLLRLRRLLLLRRLRL.lean) | 4, 4, 2, 1 | Conditional on entrance |
| [LLRRRLLLRLRRRLLL](Short1600/SitesLLRRRLLLRLRRRLLL.lean) | 4, 4, 2, 1 | Conditional on entrance |
| [LLRRRLLLRRLLLRLL](Short1600/SitesLLRRRLLLRRLLLRLL.lean) | 6, 6, 3, 1 | Conditional on the 948 departures and translation from time 38,648,513 |

The [finite scan](scan_atlas_spatial.py) uses the pinned [Atlas list](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv). For 4,877 rows it uses the indicated trace file, applying the printed word's own phase test. It directly simulates the other three from blank because the release omits their trace CSVs. These calculations assume the catalogue clocks and drifts. The counts below are computational results on literal spellings, including entries that share a trace.

| Strict steps | All 4,880 | Primitive 4,843 |
| --- | ---: | ---: |
| None | 3,707 | 3,694 |
| Ordered to counts only | 904 | 889 |
| Counts to phases only | 87 | 82 |
| Phases to forced only | 172 | 170 |
| First and second | 3 | 2 |
| First and third | 3 | 3 |
| Second and third | 4 | 3 |
| All three | 0 | 0 |

[Stages.triple](Short1600/Ladder.lean) proves that three strict steps would require $b=ci$, $a=cij$, $d=cijk$ with $i,j,k>1$. Only 92 entries have at least three prime factors of $d$, counted with multiplicity. Just seven reduce from $d$ to a proper divisor $a$ retaining at least two prime factors. All seven have $a=b=c$ in the scan. A future search can use the first two filters before computing any phase sets.

## Twenty more paths from blank

The [first ten](Short1600/Pilot.lean) cover replay lengths above 1,300,000 through 1,450,000 moves. The [next ten](Short1600/Rows.lean) reach 1,600,000. The cutoff is observation onset plus one least positional period. All twenty literal words are primitive and flexible. [The proof](Short1600/Flexible.lean) gives a permanent rectangle starting at the first success on each. Allowing another lag never gives an earlier success.

| Scope | Paths | Moves replayed | Least periods summed | Rectangle runs | Immediate successes | Delays above one period |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First ten | 10 | 13,606,262 | 13,172 | 204 | 2 | 1 |
| Next ten | 10 | 15,133,927 | 30,428 | 409 | 3 | 2 |
| New | 20 | 28,740,189 | 43,600 | 613 | 5 | 3 |
| Selected by replay length | 364 | 108,883,534 | 495,606 | 7,712 | 77 | 21 |
| Including four earlier targeted paths | 368 | 113,941,163 | 496,334 | 7,736 | 78 | 21 |

The longest new delay is 4,073 moves for `LLRRRLRRRLRLLL`. Its first passing rectangle starts at 1,328,507. On the 624-step `LLLRLLRRLRLLLLLL`, the delay of 1,249 is two periods plus one move. The 24,444-step `LLRLRLLLLRLRLRRL` passes immediately at 1,506,327. All four spatial periods there are 66 in units of $(-1,1)$.

Nine new paths change their bounding box across the period boundary. Two have a slide on which the departing and arriving cells both move an edge. These occur at offsets 133 for `LLRRRLRRRRRLR` and 1,418 for `LLRRLRLRLLLRRL`, measured from observation onset. Both occur after the first success. In the 368-path list, there are 145 changing boundary slides and 23 paired slides on 21 paths.

The [20 checked profiles](Short1600/Profiles.lean) include four reductions. Their orders in the table below agree with the exported list.

| Rule | $d,a,b,c$ |
| --- | --- |
| `LLLLRLRRLLL` | 2, 1, 1, 1 |
| `LLRLRRLRLLLRRL` | 6, 6, 2, 2 |
| `LLRRRLLLRLLLLRR` | 2, 1, 1, 1 |
| `LLRRRLLL` | 2, 2, 2, 1 |

The independent [368-path computation](spatial368.csv) finds 320 unchanged profiles, 19 strict first steps, 11 strict second steps and 18 strict third steps. No row in this sample has multiple strict reductions. This selection omits `LLRL`, which has its own [earlier blank certificate](LastFailure/Classification.lean). The computational comparison also checks the undirected edge periods against the Atlas shape catalogue. They differ from the phase periods on 17 walks, with eight shorter and nine longer.

## Replay and reuse

Run from this directory with the pinned Lean toolchain. Set `LEAN_NUM_THREADS` to limit simultaneous builds on a small machine.

```sh
python3 -B verify_short1600.py --pilot
python3 -B verify_short1600.py
python3 -B verify_short1600.py --combined
python3 -B verify_sample368.py --output verified368.html
python3 -B scan_spatial368.py > measured368.csv
python3 -B scan_atlas_spatial.py /path/to/atlas/data > pairs.csv
```

The three certificate audits regenerate and compare the Lean proposals, check theorem axioms, export typed rows and run independent simulations. The combined audit includes the four earlier targeted rows. The fourth command compares every displayed field of the reader against Lean. Pass `--atlas /path/to/atlas/data/highways.csv` to the certificate verifier to check the pinned clocks. A full audit with this option also regenerates the eight pair proposals and runs the Atlas comparison. The option `--fresh` adds a replay of imported dependencies. The optional `--decider` takes an archived turmite-autoresearch checkout.

```lean
import Short1600.Stripe
open AtlasFrontier.Short1600
#check double_reduction
#check distinguish
#check Stripe.law
#check Spatial.from_table
#check Spatial.characterize
#check Spatial.Stages.triple
#check Spatial.LLRRRLLLRLLR.stages
```

The [replay generator](generate_short1600.py) uses regular checkpoints every 2,048 moves, or every 3,072 for the period-176 case, with extra boundaries for the proofs. For six cases it checks independent groups of up to 64 segments, then joins them at their exact shared snapshots. The largest source is under 40 MiB. [Balanced literals](balanced_literals.py) recursively split a hexadecimal numeral into chunks of at most 4,096 digits. Each internal node shifts the high half by four times the number of digits in the lower half and adds the lower half. A second parser checks the full reconstructed integer against the unsplit value. The Lean kernel checks the resulting numerals in each move certificate.

Across 13,948 literals this parser checked 465,546,384 hexadecimal digits. Run `python3 -B balanced_literals.py` for a narrower comparison. A single trial with Lean 4.37.1 and one thread on a busy M2 MacBook Air used four snapshots of 192,658 hexadecimal digits each from the 24,444-step period case.

| Encoding | CPU seconds | Elapsed seconds |
| --- | ---: | ---: |
| Ordinary hexadecimal | 89.37 | 335.57 |
| Single raw literal | 11.96 | 83.32 |
| Balanced raw chunks | 1.78 | 8.18 |

Each measurement includes startup, four definitions and checks of their low 16 bits. In a separate run Lean proved full equality to the ordinary values for these four inputs and five boundary examples in 90.34 CPU seconds. These are costs of reading the numbers. The timings exclude generation and trajectory replay.

## Provenance

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits all twenty new walks to the Langton’s Ant Project, including [rule 38,379](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38379&fields=1023) for period 24,444. It also cites [rule 11, highway 6](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=895) and Tim McNamara’s rectangle certificate for `LLRL`. Six other primitive examples in the pair table have unassessed discovery priority in the Atlas.

The site comparison builds on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). We use his [archived rectangle checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) for an independent comparison. All 17,490 tests agreed. For each word and its whole-word mirror we checked every start from one move before observation onset through one move after first success, plus one least period after first success. See [NOTICE](../../NOTICE.md) and the [earlier spatial study](SHORT1300.md).

The [next roster](next-2000000.csv) selects seven more flexible cases through 1,800,000 and ten more through 2,000,000 moves. The last line is the separate 19,342,293-move rigid control.
