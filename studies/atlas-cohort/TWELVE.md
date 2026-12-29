# Four onset times for LLLLLRRLLRLL

[Lean theorem](Twelve/Onsets.lean#L157) · [Classification](Twelve.lean) · [Other lags and turn sequences](TWELVE-ALL.md) · [Interactive comparison](FRONTIER2060.md#tracker) · [Four priorities](PROGRESS.md)

The primitive rule **LLLLLRRLLRLL** gives four different answers to “when does the highway start?” Begin at the origin facing north on the infinite blank plane. Time *t* counts completed physical moves, so the ant at *t* is about to read, turn, write and depart. Compare *t* with *t* + 74, shifting the earlier position one cell east and one north.

| First time | What holds at a start *T* | Proof |
| ---: | --- | --- |
| **162** | Positions agree after translation for every *t* ≥ *T*. | [`positions_iff`](Twelve/Onsets.lean#L86) |
| **163** | Positions and incoming headings agree for every *t* ≥ *T*. | [`poses_iff`](Twelve/Onsets.lean#L74) |
| **187** | Positions, incoming headings and phases read before writing agree for every *t* ≥ *T*. | [`events_iff`](Twelve/Onsets.lean#L100) |
| **223** | Some full axis-aligned rectangle satisfies Tim McNamara’s four propagation conditions at *T*. | [`rectangles_iff`](Twelve/Onsets.lean#L147) |

[`four_onsets`](Twelve/Onsets.lean#L157) proves **each property holds if and only if *T* is at least its threshold** for this fixed lag and drift. The last row concerns a sufficient certificate. Its rectangle can vary with the start. The [extension](TWELVE-ALL.md) treats the choice of lag and the coarser comparison of turns.

## Why the path settles before the readings

At time 161 the ant is at (1, −2). At 235 it is at (2, 1), missing the required position (2, −1). [One move later](Twelve/Onsets.lean#L29) the positions align. At 162 the ant faces north and reads phase 9, turning right. At 236 it faces south and reads phase 0, turning left. Both leave heading east.

Between times 163 and 186 inclusive, the poses agree after translation. Exactly three pairs of phases differ. The phases are numbered 0 through 11.

| Earlier time | Later time | Earlier phase | Later phase | Turns |
| ---: | ---: | ---: | ---: | --- |
| 178 | 252 | 10 | 1 | L, L |
| 180 | 254 | 0 | 1 | L, L |
| 186 | 260 | 11 | 2 | L, L |

Repeated letters within a primitive rule allow distinct phases to produce the same turn. [`Comparison.sound`](Twelve/Comparison.lean#L42) checks two replay segments from the actual blank orbit, covering all 24 comparisons. From time 187 the [verified entrance](Twelve/Walk.lean#L91) uses a 4 × 6 panel with one corner omitted. [`readings_of_entrance`](Twelve/Persistence.lean#L14) extends the comparison to every later time. Together these give the [complete discrepancy table](Twelve/Onsets.lean#L65).

## Why the rectangle takes 36 more moves

The last mismatched pair writes 0 and 3. At time 187 the omitted southwest corner (1, −1) holds 0. Its translated copy (2, 0) holds 3 at time 261. These values compare **two different times**.

The mismatch [persists](Twelve/Persistence.lean#L33). If the earlier walk ever visited that corner again, the walk one period ahead would simultaneously visit its translated copy. Their reads would disagree, contradicting the event theorem. Until such a visit, neither cell in the comparison can change. A full rectangle guarantees agreement throughout its forward translates, so [no subsequent rectangle can contain the corner](Twelve/Persistence.lean#L61).

Every 74-departure block starting at 187 through 222 contains both of these departures.

| Time | Position |
| ---: | --- |
| 222 | (1, 3) |
| 254 | (3, −1) |

The first forces the rectangle to include column 1, the second forces row −1. Their intersection is the forbidden corner. This [single argument](Twelve/Onsets.lean#L121) excludes every placement and enlargement. Before 187 the readings themselves preclude a rectangle.

At **223** the block loses its last departure in column 1. The [full rectangle](Twelve/Walk.lean#L109) [2, 5] × [−1, 5] works. Its [28 cells are necessary](Twelve.lean#L92) at this time because three departures force all four bounds.

### Why every later start works

A [second certificate at 223](Twelve/Margin.lean) uses [2, 6] × [−1, 6]. Its extra row and column contain the next translated copy of every departure. Two reusable facts suffice.

* [`Rectangle.delay`](Twelve/Delay.lean#L51) allows any delay within a period when this margin is available. A delayed block takes the end of the first period and the start of the next one. All departures remain inside. Earlier writes cannot affect the leading edge or strip ahead, and propagation supplies the overlap equality.
* [`Rectangle.advance`](Twelve/Delay.lean#L24) moves any certified rectangle and its start forward by one whole period.

Writing *T* − 223 as a remainder plus a multiple of 74 proves [a 5 × 8 rectangle exists at every later start](Twelve/Margin.lean#L28). This is a uniform upper bound. The 28-cell minima concern the particular starts 223 and 384. A [fixed box for all 74 starts](TWELVE-ALL.md#a-second-distinction-in-the-size-of-the-certificate) from 223 through 296 needs all 40 cells.

## Least lag and flexibility

The [blank classification](Twelve/Walk.lean#L94) proves the least positional lag is 74 via `classified.least`. [`least_observation`](Twelve.lean#L33) proves the same least lag for observations on the blank walk. These minimality statements quantify over possible positive lags and nonzero displacements separately from the fixed-parameter onset theorem.

The minimum late visit count is one. Initial phases 0 and 1 both turn left. With the initial pose and **entire position sequence** fixed, [`result`](Twelve/Walk.lean#L97) supplies other initial tapes realising least observational period 74*d* for every positive integer *d*, and one with no observational highway. These alternative tapes may have infinite support. This adds one flexible spelling to priority 4.

## Prior reports and McNamara’s test

The [pinned Atlas entry](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/12/LLLLLRRLLRLL.md) credits the [volunteer Langton’s Ant Project](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3487&fields=895) for the highway report, rule 3,487 and highway 290. The Atlas already records 162, 163, 187, the period and drift. The [survey](../primitive-highways/survey/) predicted flexibility.

Tim McNamara’s [archived result, line 3,087](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L3087) gives the mirror spelling `RRRRRLLRRLRR` and a successful 28-cell rectangle at 162 + 3 × 74 = **384**. This was a sampled time in [his protocol](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L37-L39), with no claim of earliest success. The preliminary search for 223 used [his checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py#L87-L124), which uses the departure bounding box.

The [Lean definition](Eleven/Rectangle.lean#L12-L23) from the [eleven-letter study](ELEVEN.md) has two highway requirements, `positive` for the lag and `moves` for the nonzero drift. Its other six fields implement [McNamara’s four clauses](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25). Let *v* denote the drift and *W* the rectangle.

| Clause | Lean fields | What is required |
| --- | --- | --- |
| (a) | `inside`, `cell`, `heading` | Each of the period’s departures lies in *W*. The endpoint pose is the translated initial pose. |
| (b) | `overlap` | For *z* and *z* + *v* in *W*, the initial phase at *z* equals the final phase at *z* + *v*. |
| (c) | `leading` | Initially *z* in *W* is blank if *z* + *v* is outside. |
| (d) | `ahead` | Initially every *z* + *kv* outside *W* with *z* in *W* is blank for every natural *k*. The case *k* = 0 is vacuous and there is no upper bound. |

At 384 Lean checks [4, 7] × [1, 7] in Atlas coordinates and proves [minimal area 28](Twelve.lean#L100). [Reflection](Eleven/Mirror.lean) swaps east and west and exchanges left with right. The [mirror theorem](Twelve.lean#L13) gives [−7, −4] × [1, 7] with drift (−1, 1). Numbering rows southwards as in the CSV gives [−7, −4] × [−7, −1] with drift (−1, −1). The proof also reflects back to the literal Atlas word. Neither the sampled witness nor the Python search is a premise of the earlier onset proof.

## Verification and reuse

From the repository root run

```sh
python3 -B studies/atlas-cohort/verify_twelve.py --fresh
```

The [verifier](verify_twelve.py) audits 63 named declarations, reconstructs 14 complete snapshots and the four packed panels, and runs five negative tests. An independent walk with unreduced visit counts matches the digest of the [74-departure Atlas trace](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/traces/LLLLLRRLLRLL.csv). It checks all nine survey fields and the masked entrance at 187, with 23 rays, 115 ordered comparisons and 50 distinct sites. The `--fresh` flag requests kernel replay of the import closure.

For the separate upstream comparison add `--mcnamara /path/to/turmite-autoresearch`. The checkout must contain commit `a9dfa4db41fd804621538207b652c955bd8db982`. After checking the source and CSV digests, the verifier runs the original Python checker with independently reconstructed states and compares the full final tapes and poses. It excludes the Rust dumper. Of starts 0 through 222, 124 fail clause (a) and 99 fail clause (b). The checker accepts all starts 223 through 296 and the sample at 384.

Within this study, `import Twelve` and open `AtlasFrontier.Verified.LLLLLRRLLRLL` for the worked example. For other rules, `Twelve.Comparison`, `Twelve.Persistence` and `Twelve.Delay` import the general verification machinery without the twelve-letter example.
