# One gap for every power of LR

[Lean theorem](LRPowers.lean) · [Five survey entries](next-43.csv) · [Reproduction script](verify_lr_powers.py) · [Other gap patterns](GAP-TYPES.md)

**Every literal power of `LR` follows the same path from blank.** Repeating the letters changes the first time all observations translate, yet the successful starts of Tim McNamara’s rectangle test stay exactly the same. Lean proves this for every positive exponent and every lag. The five powers in the shortlist have exponents 2 through 6.

## The result

Let *k* be the number of copies of `LR`. Keep all *2k* phases distinct. Begin on the blank square lattice at the origin facing north. At time *t* the head has made *t* moves and the next symbol has yet to be incremented.

| Literal word | Positions | Pose and relative turns | Full observations | First rectangle | First permanent success | Path classification |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `LR` | 9,976 | 9,977 | 9,977 | 10,077 | 10,181 | Rigid |
| `(LR)^k`, *k* ≥ 2 | 9,976 | 9,977 | 10,077 | 10,077 | 10,181 | Flexible |

For positions, poses and full observations, a positive lag works exactly when the start reaches the indicated clock, the lag is *104m* and the drift is *(2m, −2m)* for some integer *m* ≥ 1. Relative turns have the same lag condition as poses.

The [rectangle spectrum](LRPowers.lean) distinguishes two cases.

* For **lag 104**, exactly 76 consecutive starts work at 10,077–10,152. The next **28 starts fail**, at 10,153–10,180. Every start from 10,181 works.
* For **every larger multiple** the first success is 10,181 and all later starts work. All other lag and drift pairs fail.

The first rectangle also gives the earliest success if we allow any lag. The last failure is 10,180 even with that choice. The interruption concerns a certificate for the field in a box. The head keeps its steady motion.

## Why the clocks differ

A site with *c* previous departures holds phase *c* modulo *2k*. Its turn depends only on parity. [The existing power projection](LRPowers/Base.lean) transfers the position and heading of the [verified LR walk](Segmented/LR.lean) to every power. The [new count replay](LRPowers/Tally.lean) checks one sequence of 29 segments ending at move 10,181. Each cell stores an unreduced departure count in six bits. Leaving the frame or overflowing a count rejects the replay. The decoding theorem is generic in the base word and the exponent.

From 9,977, the first **98** pairs of reads a period apart agree. The two exceptions on this entire pose tail occur at 10,075 and 10,076. The departure counts at the compared heads are respectively (3, 5) and (7, 9). Reduction modulo 2 erases both differences. Every larger even modulus preserves them. [The read theorem](LRPowers/Reads.lean) shows the same two exceptional times for every positive lag multiplier on every proper power. The raw pairs above describe the comparison one period apart.

The minimum visit count on a clear late block is one. For every proper power, phase 2 is the least positive alternative giving the same initial turn. This yields the [flexible classification](Frontier/Classification.lean) for the whole physical path. Among valid initial tapes following that path, each positive multiple of 104 can be the least eventual observation lag, and some tape has no steady observational highway. These alternatives can have infinite support. The blank tape itself has least lag 104.

## Why the rectangle returns

Compare the field at *S* with the field *104m* moves later shifted back by *(2m, −2m)*. Once observations translate, the two fields receive identical updates at paired head locations. The set of disagreements stays fixed. [The inventory theorem](LRPowers/Conflicts.lean) counts each conflicting cell once, even when several counts reduce to the same phase.

| Word | Fixed quadrant from its observation onset | *m* = 1 | *m* ≥ 2 |
| --- | --- | ---: | ---: |
| `LR` | *x* ≥ 14, *y* ≤ 10 | 14 | 12 |
| `LRLR` | *x* ≥ 15, *y* ≤ 9 | 6 | 6 |
| *k* ≥ 3 | *x* ≥ 15, *y* ≤ 9 | 10 | 10 |

On the common smaller quadrant, six marks remain for every *k*. Four more marks along *x* = 15 have count four, so they disappear modulo 2 and modulo 4. The proof treats actual symbol conflicts separately from disagreements at the head.

* The root has 100 earlier starts with translating observations. Each candidate box there contains the conflicting cell (14, 5).
* From 10,077, two [explicit boxes](LRPowers/Boxes.lean) suffice for the 76 successful least-lag starts. They lie in a region where unreduced counts agree under one period of translation.
* Departures at 10,180 and 10,256 are at (16, 6) and (20, −2). Any box containing both must contain **(16, −2)**. This mark conflicts at every multiple, and the head never reaches it on the tail because every departure satisfies *x + y* ≥ 18. The block starting at 10,153 is the first 104-move block to include both departures. Every larger multiple already includes both at 10,077.
* From 10,181 all departures have *x* ≥ 17 and *y* ≤ 7. The entire tight box for any multiple lies in the matching region.

## Reuse and checks

Run these commands from `studies/atlas-cohort`. The second command also replays the imported dependencies and the new declarations in a fresh Lean kernel environment.

```sh
lake build LRPowers
python3 -B verify_lr_powers.py --fresh
lake env lean --run LRPowersExport.lean
```

The export reads five proof-carrying records. The audit checks the generated checkpoints, the survey, the previous gap scan and 29 axiom reports. It replays the literal words independently in Python for exponents 1–7 and 37, comparing clocks, failed reads and conflict sets at multipliers 1, 2, 3, 7 and 17. This example checks a power beyond the five listed spellings.

```lean
import LRPowers
open AtlasFrontier AtlasFrontier.LastFailure AtlasFrontier.LRPowers

example : Good (rule 37 (by decide)) 10152 104 drift :=
  (rectangles _ (by decide : 0 < 1)).mpr (by decide)

example : ¬ ∃ q v, Good (rule 37 (by decide)) 10180 q v :=
  fun h => (by decide : ¬ ((10077 ≤ 10180 ∧ 10180 < 10153) ∨ 10181 ≤ 10180))
    ((any_rectangle _).mp h)
```

Optional checks use the [pinned Atlas CSV](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) and a checkout containing [McNamara’s archived decider](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider).

```sh
python3 -B verify_lr_powers.py --atlas /path/to/highways.csv --decider /path/to/turmite-autoresearch
```

All 7,452 decider comparisons agreed, covering each start from 9,976 through 10,182, exponents 1–6, multipliers 1–3 and both orientations. The comparison uses the decider’s downward vertical axis and reflects horizontally when exchanging L and R.

A separate local Golly 5.0 RuleLoader check used the bridge’s supported exponents 1–4. All 88 full endpoint comparisons matched pinned TurmiteCore and a literal Python replay. Of these, 40 also coincided with decoded packed checkpoints. Each word used times 9,975–9,977, 10,048, 10,075–10,077, 10,079–10,081, 10,136, 10,152–10,153, 10,179–10,181, 10,255–10,257 and 10,283–10,285. The check covered the pose and every nonzero phase. Golly visited history was unmeasured.

## Attribution and scope

The Atlas records these highways, contributors and three dynamical clocks. The [previous scan](gap-scan.csv) already predicted the one-period gap. Tim McNamara supplied the [translated-cycler criterion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). His [exact-footprint discussion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) credits Hao Ke on unread marks. The [visit-count study](../primitive-highways/README.md) traces the multicolour rank argument and earlier work. This extension supplies the common proof from blank for every exponent, the two exact read exceptions, and the complete lag-dependent rectangle and conflict formulas.
