# Testing for three strict reductions of spatial period

[Seven endpoint tests](Short2000/Screen.lean) · [General lemmas](Short2000/Triple.lean) · [26 blank walks](Short2000/Bound.lean) · [37 entrance tests](Short2000/Entrances.lean) · [17 new replays](short2000-verified.csv) · [385 paths](Short2000.lean)

[LLRL](SHORT1600.md) exhibits two strict reductions. Could all three occur on one walk? The previous numerical comparison left seven particularly interesting cases. **All seven now have Lean certificates excluding a triple reduction.** Two proofs start from blank, four need entry into a prepared zone, and one requires a specified translating block. **Lean also excludes three strict reductions on all 385 walks in our blank sample, unconditionally.** The unrestricted existence question remains open.

## One obstruction at each end

Write the displacement in one least position period as $v=dg$, with $g$ the primitive integer direction. Measure shifts in units of $g$. Denote the least positive shifts preserving the ordered path, eventual visit counts, sets of allowable initial phases and forced sites by $d,a,b,c$. A forced site must initially have phase zero on every valid board that follows this blank walk. The [divisibility theorem](Short1600/Ladder.lean) gives

$$c \mid b,\qquad b \mid a,\qquad a \mid d.$$

If all three steps are strict, then $8c\le d$. The [endpoint lemma](Short2000/Triple.lean) therefore asks only whether the forced sites can repeat after any positive shift at most $d/8$. It needs no numerical estimate of $a$ or $b$.

The [previous scan](scan_atlas_spatial.py) found seven rows with $a<d$ and at least two prime factors left in $a$, counting multiplicity. For the first we reuse the [exact forced-site law](Short1300/Diagonal.lean). In every other row, Lean verifies a pair of cells whose forced status differs at each indicated shift. The positions are compared modulo the **whole** displacement. The [transfer theorem](Short1300/Transfer.lean) makes each clash persist arbitrarily far downstream.

| Word | $d$ | Obstruction to small $c$ | Hypothesis |
| --- | ---: | --- | --- |
| [LLLLLRRRRRRRLL](Short2000/NoLLLLLRRRRRRRLL.lean) | 60 | Every period is divisible by 20 | From blank |
| [LLLLLLLRRRRRRRL](Short2000/NoLLLLLLLRRRRRRRL.lean) | 30 | Shifts 1, 2, 3 fail | From blank |
| [LLLLLLLRRRRRRRRR](Short2000/NoLLLLLLLRRRRRRRRR.lean) | 24 | Shifts 1, 2, 3 fail | Entry |
| [LLLLRLLLLLRLLRLR](Short2000/NoLLLLRLLLLLRLLRLR.lean) | 18 | Shifts 1, 2 fail | Entry |
| [LLLLRLLLLLRLRRRR](Short2000/NoLLLLRLLLLLRLRRRR.lean) | 18 | Shifts 1, 2 fail | Translating block |
| [LLRRRLLLLRLRLLRR](Short2000/NoLLRRRLLLLRLRLLRR.lean) | 12 | Shift 1 fails | Entry |
| [LRLLRLLLLLLRLLLL](Short2000/NoLRLLRLLLLLLRLLLL.lean) | 20 | Shifts 1, 2 fail | Entry |

Each conditional file defines its own `Hit`. The four entrance hypotheses identify the state in the prepared zone at a specified time. The block hypothesis requires perpetual translation from that time and the displayed list of departure cells. Lean checks minimality of its time lag. An independent numerical replay from blank agrees on all 7,076 departures starting at 9,372,833 for `LLLLRLLLLLRLRRRR`. This finite comparison leaves the translation hypothesis open.

## What the larger screen certifies

The [screen](Short2000/Screen.lean) separates all 4,880 labels in the pinned Atlas into three groups. Python checks the match with the catalogue. Lean checks the arithmetic and the conclusions below for the displayed inputs.

* **4,788** proposed displacements cannot support a chain of three proper positive divisors. This is a statement about their greatest common divisors. Applying it to an actual walk requires the proposed displacement for its least position period.
* **85** other rows have 140 proposed pairs of counts. For each possible proper divisor of $d$, Lean verifies that some tested shift is a multiple of the divisor and its displayed counts differ. If the counts hold on the actual walk, the first reduction already fails. [The exact-period proof](Short2000/Observed.lean) uses the Euclidean algorithm to cover arbitrary shifts.
* **Seven** use the separate endpoint arguments above.

For example, the largest $d$ is 4,368 for `LLRLRRLRRRLLLLL`. Shifts of 2,184, 1,456, 624 and 336 yield count pairs $(14,15),(13,12),(2,0),(13,14)$ at four different test sites. These four comparisons suffice if the observed data are correct. This row remains conditional.

For [26 of the 85](Short2000/Bound.lean) we discharge the count hypotheses from existing blank proofs, including the 54,280-step block of [LLLLLLLRRLLRLLL](Short2000/BoundLLLLLLLRRLLRLLL.lean) and the three vertical walks sharing [one prefix](Short2000/BoundLRLRLRRLLLRRLRR.lean). Each `Bound` matches the literal rule to its entry and checks the measurements on the proved block. Another [37 certificates](Short2000/Entrances.lean) discharge the measurements assuming entry into their prepared zones. Each [Prepared](Short2000/Prepared.lean) record states its entrance condition and constructs a `Bound` when that condition holds.

This leaves **22** count certificates depending directly on observations. Including the seven endpoint arguments, the 92 cases surviving the arithmetic test divide into 28 proved from blank, 41 conditional on entrance, 22 requiring measured counts and one requiring a translating block. The last two groups remain survey predictions about the actual blank walks.

## A proof for every walk in the 385-path sample

The [axis-independent formulation](Short2000/Axis.lean) compares any cell and its proposed translate after adding sufficiently many copies of the full displacement to both. The starting copy can depend on the cell. For each pair, comparing visit counts, available phases or forced status on all later copies is equivalent to comparing the same feature on the quotient. When the horizontal drift is nonzero, the result agrees with the previous half-plane formulation. The new definition works on vertical walks too.

[Triple.spectrum](Short2000/Axis.lean) gives each feature a least positive period. The full displacement always works. If a smaller positive period exists, descend to a least one. Dividing any other period by it produces a remainder which is also a period, so the remainder must vanish. The three spectra therefore have the required divisibility form.

The [sample test](Short2000/SampleBound.lean) connects the general result to the verified blank trajectories. [Short2000.spatial](Short2000.lean) proves the existence of the four periods, their divisibility chain and at least one equality for every member of the actual typed list of 385 walks from blank. For 360 walks the arithmetic test suffices. Of the other 25 walks, 23 have a first-step obstruction and two use the endpoint proof. Lean checks the literal words and displacements for the matches. This includes six vertical cases among the 25. None of the conditional entrance, count or block hypotheses above is needed for this sample.

## Seventeen more walks through two million moves

We selected primitive flexible words by the cost of replaying to the observational onset plus one least period. The [seven pilots](Short2000/Pilot.lean) end by 1,800,000 moves. The [other ten](Short2000/Rows.lean) end by 2,000,000. Lean checks all 30,581,782 moves from blank and proves that, on each new walk, a rectangle exists at a given start for some positive lag exactly from the reported first pass onward.

| Sample | Paths | Immediate passes | Four distinct onsets | Box runs | Changing wraps | Paired slides |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| New | 17 | 4 | 8 | 304 | 9 | 0 |
| Selected by replay length | 381 | 81 | 193 | 8,016 | 152 | 21 |
| With four targeted walks | 385 | 82 | 194 | 8,040 | 154 | 23 |

The largest new delay after observation is 1,135 moves for [LLLRLRRLRRLLRL](Short2000/LLLRLRRLRRLLRL.lean), from 1,845,508 to 1,846,643. Only [LLRLRRLRLLLLRLR](Short2000/LLRLRRLRLLLLRLR.lean) has an observation-to-rectangle delay longer than its period, 964 moves against 336. Across all 385 walks the total wait from positional onset to first rectangle exceeds one period 46 times. In 17 of these, neither constituent wait alone exceeds that period. The two known interruptions retain their complete classifications in [passing](Short2000.lean).

Lean also proves the [four spatial periods](Short2000/Profiles.lean) on every new walk. Only four have a strict reduction.

| Word | $d,a,b,c$ |
| --- | --- |
| `LLRLLLLRLLRLLRR` | 6, 3, 3, 3 |
| `LLRRLRLLLLLRLLR` | 6, 3, 3, 3 |
| `LLRLRRLRLLLRRLL` | 6, 6, 2, 2 |
| `LLLRLLLLRLLLRRRL` | 10, 5, 5, 5 |

An independent [numerical comparison of 385 trajectories](spatial385.csv) goes further. It finds 333 unchanged, 22 strict first steps, 12 strict second steps and 18 strict third steps. No walk in this selected sample exhibits two reductions. The wider Atlas contains [examples of two](spatial-pairs.csv).

## Reproduction

Run in this directory with the pinned Lean toolchain. Limit `LEAN_NUM_THREADS` on a memory-constrained machine. The generator uses [balanced literals](balanced_literals.py), checkpoints at most 2,048 moves apart and additional boundaries for proofs. The kernel checks the same segment relation on the resulting natural numbers. The generated replay files contain 15,074 board literals totalling 623,984,046 hexadecimal digits. Each module is under 41 MiB.

One interval needed finer checkpoints. In the [period 164 proof](Short2000/Period164Part01.lean), a group of 64 intervals was still checking after 21 minutes on an M2. Testing the intervals individually isolated the slowdown to moves 229,376 through 231,423. The [generator](generate_short2000.py) now emits seven intermediate boards and composes eight certificates of 256 moves to prove the same statement. The revised group checked in 75 seconds on the same M2 under Lean 4.37.1. These times reflect concurrent work, and we have no general timing bound for other inputs.

```sh
python3 -B verify_short2000.py --pilot
python3 -B verify_short2000.py --combined
python3 -B verify_sample385.py --output verified385.html
python3 -B scan_spatial385.py > measured385.csv
```

The combined audit compares typed exports with the stored rows, checks theorem axioms and runs independent simulations. Add `--atlas /path/to/atlas/data/highways.csv` to regenerate the [screen](generate_triple2000.py), [26 blank bindings](generate_observed2000.py) and [37 entrance bindings](generate_entry2000.py), then rescan the catalogue, including three long numerical replays without trace CSVs. The [17 profile proofs](generate_spatial2000.py) regenerate without the Atlas. Add `--decider /path/to/turmite-autoresearch` for the archived independent rectangle tests. The optional `--fresh` replays the entire import closure and is expensive. Three large entry checks used a 48 GB machine. Under concurrent load, a 16 GB machine had terminated one of the builds and a separate replay.

For the reusable results alone, `import Short2000.Axis` brings in the general quotient and transfer theorems without the new data sets. The following checks include the concrete proofs.

```lean
import Short2000
open AtlasFrontier.Short2000.Triple
#check endpoint
#check remaining
#check along_iff
#check along_exact
#check Proofs.LRLRLRRLLLRRLRR.result.exact
#check Prepared.exact
#check partition
#check levels_halfplane
#check AtlasFrontier.Short2000.spatial
```

The [next roster](next-2500000.csv) has nine candidates through 2,200,000 moves and eight more through 2,500,000, followed by the separate rigid control. The numerical prediction for `LLRLRLLLLRLRLR` deserves special attention. It fails at 2,261,509–2,261,510, passes at 2,261,511, then fails again at 2,261,597–2,261,728. Its proof will need separate first-pass and permanent-pass times.

## Attribution

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) credits all 17 new replays to the Langton’s Ant Project. For `LLRRLRLRLRLR` it cites [rule 2,732, highway 246](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2732&fields=895) and [Tim McNamara’s earlier rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L2241).

The spatial tests build on Atharva Jillhewar’s visit classes and McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). His [archived checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) supplies an independent rectangle comparison. We test each rule and its mirror at every start from one move before observation through one move after first success and again one period after first success, 10,896 checks in all. The results agreed on every check. See [NOTICE](../../NOTICE.md).
