# When does a highway begin?

Each row starts on a blank lattice facing north. A clock counts completed moves. A pose includes the incoming heading. A full observation also includes the phase read before writing. The last column asks when an axis-aligned rectangle can certify the highway using [McNamara’s conditions](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25).

| Literal rule | Least lag | Position | Pose or turns | Observation | Rectangle |
|---|---:|---:|---:|---:|---:|
| [`LLLLLRRLLRLL`](TwelveAll.lean) | 74 | 162 | 163 | 187 | 223 |
| [`LLLLLLRRRRR`](PairAll.lean) | 78 | 194 | 195 | 205 | 259 |
| [`LLLLLLRLRLR`](PairAll.lean) | 82 | 190 | 191 | 209 | 259 |
| [`LLLLLLRRRRLRL`](Thirteen.lean) | 180 | 210 | 211 | 233 | 291 |

Every threshold permits a fresh choice of positive lag and displacement where applicable. The rectangle may also vary. See `four_onsets_any_lag`, `pair_times` and `four_onsets` for the quantifiers.

## Two different speeds, one rectangle

The middle rows share [the box](Pair259/Common.lean) [2, 5] × [−1, 5] at every start from 259 through 309, on separate tapes. Their heads can agree in pose and read different phases. Two departures force [a corner](Corner.lean) inside every competing panel. A conflicting phase at that corner rules out earlier certificates. [`exact_interval`](PairAll.lean) gives the least common panel across any closed interval of eligible starts.

In [McNamara’s December data](https://github.com/timClicks/turmite-autoresearch/blob/17547617e488f7d7831a2b47b575991ff7f408a3/experiments/active/2026-12-highway-exact-footprint/results/census/steps.csv#L630-L633), the reflected [period-82 case](https://github.com/timClicks/turmite-autoresearch/blob/17547617e488f7d7831a2b47b575991ff7f408a3/experiments/active/2026-12-highway-exact-footprint/results/census/steps.csv#L774-L777) and period-78 case both pass at the sampled clock 272. The Lean results locate 259 between samples.

## A separate finite-board check

The last rule translates by (2, 2) in east/north coordinates. [`Exit.archived`](Thirteen/Exit.lean) derives the [mirror's 4,096-square scan](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/results/census_scan.csv#L8069) at move 184,305 with 18,438 distinct in-board sites. The finite scan itself establishes no period.

## Reproduce

From this directory run `python3 -B verify.py --fresh` with Lean 4.37.1. This separate Lake project uses the local bridge and the [diagonal study](../diagonal-highways/proofs/). Import `Onsets` for the combined results or `TwelveAll`, `PairAll` or `Thirteen` separately. The proof sources are the module versions of the matching files in the companion's `studies/atlas-cohort`. The companion checks that the proof bodies agree. See [credits](../../NOTICE.md).
