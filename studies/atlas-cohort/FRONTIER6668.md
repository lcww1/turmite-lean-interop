# Atlas classifications through positional lag 6,668

[Lean census](Frontier6668.lean) · [Visit counts](Frontier6668/Residue.lean) · [Proof schedule](Frontier6668/Schedule.lean) · [Long control](MEGA16.md) · [Four priorities](PROGRESS.md) · [Previous batch](FRONTIER3884.md)

All **seven new spellings** are primitive and flexible on their prepared panels. Their blank walks have verified prefixes of **1,048,576 moves each**. The proposed entrances match numerical replays. The proof from blank remains conditional on reaching each entrance.

The [selection](generate_6668.py) takes every frontier row with 3,884 < *p* ≤ 6,668. The new periods contain 37,220 departures, bringing the total to 504,078. The [combined result](Frontier6668/Verified.lean) covers **876 of 886** frontier cases, with 857 flexible and 19 rigid. Ten cases remain outside this proof.

[Flexibility](Frontier/Classification.lean) holds the rule, starting pose and full position sequence fixed. For each positive multiple of the least positional period, some initial tape realizes that multiple as the least observational period. Another tape gives no observational highway. These alternative tapes may have infinite support.

## Where to look for a rarely visited class

Consider `LLLLLLLLLRLRRLRR`, with period 5,376 and displacement (10, 10). Grouping departures by the line *y* − *x* gives a minimum count of four. To detect alternative phases one needs the classes modulo the full displacement, so the residue of *x* modulo ten matters too.

**Every class attaining the true minimum of two lies on a line with at least 61 departures.** Restricting a search to the least visited lines would miss all eight minimizing classes. The class represented by (0, 161) attains the bound 61 on its line. The exact minimum allows phase offsets 1 through 7. Using the whole-line minimum loses 6 and 7.

The reusable [`Frequency.sound`](Frontier6668/Frequency.lean) checks a proposed set containing every occupied key below a frequency threshold. It removes the proposed keys, sorts the rest and checks the minimum remaining group size. [`Hidden.rare_iff`](Frontier6668/Residue.lean) uses the threshold three and verifies each proposed key has count two. This certifies the complete list, so [`Hidden.hidden`](Frontier6668/Residue.lean) can check a bound on every minimizing class.

For `LRLLRLLLLLLRLLLL`, period 4,680 and displacement (−20, −20), the line *y* − *x* = −953 has ten departures. Ten different classes have one departure each, at residues 0 through 4 and 10 through 14 modulo twenty. At one visit there are twelve alternative phases. [`Example.cutoff`](Frontier6668/Residue.lean) proves an alternative exists exactly through four visits. Using the whole-line minimum of ten loses all twelve.

| Rule | Least positional period | Drift | Minimum visits, exact / line | Alternative phases, exact / line |
| --- | ---: | ---: | ---: | ---: |
| `LLLLLLLLLRLRRLRR` | 5,376 | (10, 10) | 2 / 4 | 7 / 5 |
| `LLLLLLLRRRLLRRLL` | 5,908 | (8, −8) | 1 / 1 | 10 / 10 |
| `LLLLRLLRRRRRLLLL` | 4,484 | (8, −8) | 1 / 8 | 9 / 0 |
| `LLRLRLLLLRLRLRRR` | 6,668 | (−22, −22) | 1 / 4 | 8 / 1 |
| `LLRRRLRLLRLLLRLL` | 5,896 | (14, 14) | 1 / 2 | 9 / 5 |
| `LRLLLRLLRRRRRRLL` | 4,208 | (−12, −12) | 1 / 1 | 7 / 7 |
| `LRLLRLLLLLLRLLLL` | 4,680 | (−20, −20) | 1 / 10 | 12 / 0 |

Of 62 accepted (spelling, phase) pairs, the line test keeps 28. Five sets shrink and two become empty. Across 318 cases compared since lag 420, line grouping increases 193 minima and loses every alternative in 57 cases. Failure of that approximation cannot establish rigidity.

For each positive phase offset below the word length, [`all_visits`](Frontier6668/Residue.lean) proves agreement for any number of visits exactly up to the length of the matching initial run of turns.

| Matching turns | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Offsets out of 105 | 40 | 31 | 11 | 5 | 9 | 2 | 3 | 3 | 1 |

## What doubling the prefixes buys

The [walk](Frontier6668/Walk.lean) uses the frame [−136, 184) × [−136, 264) with four bits per cell. No earlier opening transfers. After the first 256 moves we check at 1,024 and every multiple of 1,024 thereafter. Each second block imports the complete state at 524,288. The [independent replay](verify_6668.py) uses unreduced visit counts and direction vectors, and checks all 7,175 snapshots including the complete tape in Lean.

| Seven spellings | First blocks | Additional blocks |
| --- | ---: | ---: |
| Progress from blank in moves | 3,670,016 | 3,670,016 |
| New snapshots | 3,591 | 3,584 |
| Occupied 16 × 16 tile slots across snapshots | 150,615 | 309,552 |
| Distinct nonzero tile values, summed per spelling | 21,822 | 22,994 |
| Generated Lean source bytes | 15,702,243 | 21,100,177 |

The source measure covers the seven `Half` files and seven `Moves` files respectively. Both include proof terms. The small opening proofs through move 256 live separately. Within each file the generator names repeated nonzero tile values. Occupied slots more than double while additional source costs 34% more than the first blocks. Only 477 distinct values, counted separately per spelling, appear in both blocks.

On one M5 Pro build, Lake reported 466–537 seconds per first block (median 489) and 533–603 seconds per second block (median 541). The fourteen modules were new, their older dependencies were cached and the build ran with eight Lean threads alongside other proof jobs. These are elapsed times for overlapping modules. There was only one build, and the second blocks necessarily followed their corresponding first blocks.

[`tradeoff`](Frontier6668/Schedule.lean) compares the two proof-carrying choices for the same seven rows. Doubling reduces the remaining work from 17,401,167,988 to 17,397,497,972 moves, a gain of **0.0211%** of the 17,404,838,004 moves to their proposed entrances. Even on the shortest walk, the longer prefix covers less than one percent. For the next batch, hold the prefix length fixed and direct extra replay toward a nearer entrance.

The [schedule](Frontier6668/Schedule.lean) counts only the longer prefixes. It replaces the earlier control with [16,777,216 moves](MEGA16.md), so the increase over the previous batch is 7,340,032 + 8,388,608 = 15,728,640 moves. Across 856 scheduled spellings, Lean proves **40,233,519 moves** with **1,659,355,438,306** still to reach the proposed clocks. The [partition](Frontier6668/Coverage.lean) leaves the original twenty cases outside this schedule.

The full [numerical replays](frontier6668-replay.csv) checked 4,806 rays with 29,677 comparisons at 18,930 sites counted separately by spelling. Changing a marked phase invalidated each entrance check. [`resume_plan`](Frontier6668/Schedule.lean) gives the precise suffix and entrance obligation required to turn each scheduled prefix into a proof from blank.

## Reproduction

From `studies/atlas-cohort` with Lean 4.37.1, Python 3.10 or later and a C++17 compiler for numerical replay, run

```sh
python3 -B verify_mega16.py
python3 -B verify_6668.py --replay
```

[The verifier](verify_6668.py) regenerates the certificates, checks their source hashes, compares the two prefix lengths and matches the Lean exports against the survey and receipts. `--replay` recomputes the two shortest new entrances. Substitute `--all-replays` for all seven or `--tapes DIR` to check saved `RULE.tape` files. Use `--workers 3` for three simultaneous snapshot checks and `--fresh` to replay the cumulative proof closure in the kernel.

Import `Frontier6668` for the classifications, `Frontier6668.Frequency` for the frequency bound, `Frontier6668.Residue` for the phase comparisons or `Frontier6668.Verified` for the schedule and continuation theorems.

For an offline view, run `python3 -B progress.py /tmp/atlas6668.csv --tracker /tmp/atlas6668-viewer` with fresh paths. Open `Atlas-progress-6668.html` and select a spelling under **New 7** to inspect any nonzero phase. The tracker also exports `Atlas-7-verified.csv` with the original source hashes and entrance receipts.

## Provenance

The [manifest](frontier6668-sources.csv) pins Liam Welsh’s MIT-licensed [Atlas propagation proofs](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases). Adapting them changes an import and relocates two axiom diagnostics. The trajectories, propagation certificates and survey predictions predate these checks. Full displacement grouping follows [Atharva Jillhewar’s displacement classes](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [Tim McNamara’s multicolour treatment](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). See [the general argument](../primitive-highways/Note.md), [survey attribution](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
