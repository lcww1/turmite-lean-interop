# Four onsets for LLLLLLRRRRLRL

[Blank replay](Thirteen/Walk.lean) · [Fixed lag](Thirteen/Case.lean) · [All lags and rectangle geometry](THIRTEEN-ALL.md) · [Board exit](Thirteen/Exit.lean) · [Verification](verify_thirteen.py)

The primitive 13-letter word `LLLLLLRRRRLRL` advances **(2, 2) every 180 moves**. Even after every read repeats, another **58 moves** elapse before a full rectangle works.

Start on a blank tape at (0, 0), facing north. Coordinates increase east and north. Time *t* counts completed moves. The next departure uses the phase at the current cell before the next write.

| First time | What repeats from then on | Evidence |
| ---: | --- | --- |
| **210** | Position up to translation | At 209 the cell (1, −2) would require (3, 0) at 389. The actual cell is (3, 2). |
| **211** | Position and incoming heading, also the relative turns | At 210 and 390, north turning right and south turning left both give east. |
| **233** | Position, incoming heading and phase, hence also the write | The final phase disagreement is at 232 and 412. |
| **291** | A full rectangle certificate exists | The 5 × 8 box [2, 6] × [−1, 6] works at 291. |

The last line uses the smaller of two explicit certificates at 291. `At291.certificate` gives the tight 5 × 8 panel. `margin` gives a 7 × 10 panel that can also accommodate the next 180 starts. The statement allows the box to change with the start. [The all-lag proof](THIRTEEN-ALL.md) rules out earlier starts even if the period and drift are free.

## Explore the four starts

From `studies/atlas-cohort`, build the [offline diagram](thirteen_view.py) with Python 3.10 or newer.

```sh
python3 -B thirteen_view.py --output /tmp/Thirteen.html
```

Open the resulting HTML file in a browser. It contains its own blank replay and needs no network access. Select **233**, then **290** and **291** to watch the conflicting corner disappear. In **Phases**, a pair such as **1/4** compares the earlier cell with its translated copy. Focus the board and use the arrow keys to inspect cells. Choose **Try 90 moves** for the half-period prediction or **Path** to trace a full block. The area chart gives all nine ranges of tight boxes through 471. The script checks each 180-step box independently against the four rectangle conditions.

## What the walk can distinguish

At 210 and 390 the translated positions match, but the phases are 11 and 1. The opposite turns bring the poses into agreement at 211 and 391. From 211 onwards [`paired_reads`](Thirteen/Case.lean) gives **every** disagreement with the read 180 moves later. All four pairs produce left turns.

| Earlier time | Later time | Earlier phase | Later phase |
| ---: | ---: | ---: | ---: |
| 222 | 402 | 12 | 2 |
| 224 | 404 | 0 | 2 |
| 230 | 410 | 0 | 3 |
| 232 | 412 | 1 | 3 |

For the infinite tail, the [masked certificate](Thirteen/Walk.lean) starts at 233. It uses 32 of the 40 sites in [1, 5] × [−2, 5]. Follow each selected site forward in steps of **(2, 2)**. Replacing that step by (1, 1) would mix two residue classes on the diagonal. The finite entrance check makes 93 comparisons on 59 distinct sites, with blankness beyond the checked frame.

Within this box, exactly three sites disagree with their translates on the two tapes at 233 and 413. The mask omits all three, as [`unflagged`](Thirteen.lean) proves.

| Site at 233 | Phase | Corresponding site at 413 | Phase |
| --- | ---: | --- | ---: |
| (1, −2) | 5 | (3, 0) | 10 |
| (2, −2) | 2 | (4, 0) | 4 |
| **(1, −1)** | **1** | **(3, 1)** | **4** |

The third pair explains the delay. The departures at 290 and 302 are (1, 3) and (3, −1). Any axis-aligned rectangle containing both includes (1, −1). Any competing positive lag is at least 90 by the speed in the first coordinate. Thus any candidate block starting from 233 through 290 includes both departures. [The corner obstruction](CORNER.md) propagates the discrepancy to contradict such a certificate. This argument works even before excluding the half-period. Separately, 90 moves after (3, −2) at time 233 the ant reaches (2, 1), whereas a half-translation would give (4, −1).

The actual blank walk has least observational period 180. The [survey](../primitive-highways/survey/) also predicts flexibility. [`classified`](Thirteen/Walk.lean) proves that the smallest number of visits to a sufficiently late visited cell is two. The [export](ThirteenExport.lean) reports alternative phase one. Starting there supplies the same two left turns as phase zero. Keeping the **entire position sequence** and initial pose fixed, `result` supplies other tapes with any positive multiple of 180 as least observational period, or with no observational highway. These tapes may have infinite support.

## Earlier board exit

Tim McNamara’s [morphology scan, line 8069](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/results/census_scan.csv#L8069) records an exit by the mirror `RRRRRRLLLLRLR` on a [4,096-square board](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/scripts/run_census.sh#L1-L6). It supplies no period. The [counter](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/examples/rulepat_scan.rs#L25-L46) includes the origin and every in-bounds landing, including sites whose phase returns to zero. It excludes the landing outside the board.

[`Exit.census` and `Exit.dimensions`](Thirteen/Exit.lean) give that row’s first exit, distinct in-bounds site count and dimensions as a special case of an infinite family. Use the scan’s south-positive coordinates relative to the origin at array index (*m*, *m*) on a board with indices 0 through 2*m* − 1. Reflection and the coordinate conversion together send (*x*, *y*) to (−*x*, −*y*). For any integer *n* ≥ 0 set *m* = 4 + 2*n*. The board is [−*m*, *m*)².

| Quantity | General formula | *n* = 1,022 |
| --- | ---: | ---: |
| Board side | 8 + 4*n* | 4,096 |
| First exit move | 345 + 180*n* | **184,305** |
| Exit location | (−*m* − 1, 2 − *m*) | (−2,049, −2,046) |
| Distinct in-bounds sites | 42 + 18*n* | **18,438** |
| Width and height | 7 + 2*n* | **2,051 each** |

There are 42 distinct departures before time 345. The next 180 moves use 28 distinct departure sites. Ten are repeats and 18 are new. In the original north-positive walk, the 18 new sites lie in the next two rows or columns. Translating each of the ten repeats by (2, 2) lands within those same 28 sites. Induction gives the exact history after every whole block. Its two opposite corners determine both dimensions. Lean proves these facts about the walk. The Rust implementation and the remaining descriptive columns are outside this proof.

## Attribution and checks

The [Atlas entry](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/13/LLLLLLRRRRLRL.md) already records 210, 211, 233, the period and drift. It links [volunteer rule 5,183, ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5183&fields=895) and credits Langton’s Ant Project with an earlier ordered traversal for [rule 527,296](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=527296&fields=895) on 2020-04-15, allowing reflection and a cyclic change of starting step. The contribution here is the Lean proof for this literal rule, the all-lag proof of the separation from the rectangle threshold and the explanation of the earlier board exit.

McNamara supplied the [rectangle criterion](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25) and [Python checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py#L87-L124). Neither spelling occurs in his [archived rectangle table](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv). We supplied the starts, states, period 180 and drift (−2, −2) for the mirror. The checker rejected 0–290, first failing on pose 175 times and on overlap 116 times. It accepted 291–470. At 291 its departure box is [−6, −2] × [−6, 1] in south-positive coordinates. `Exit.mirrored` proves the corresponding north-positive rectangle. This is a comparison with his implementation on specified inputs. We have no general equivalence theorem between the Python checker and the Lean predicate.

Run from `studies/atlas-cohort` with Python 3.10 or newer.

```sh
python3 -B verify_thirteen.py --fresh
```

The [audit](verify_thirteen.py) checks 51 declarations, 14 snapshots, three panels, five negative tests, all nine survey fields and the SHA-256 digest of the [one-period Atlas trace](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/traces/LLLLLLRRRRLRL.csv). A separate simulation of the mirror checks all 1,023 sizes from 8 through 4,096 in steps of four. Add `--mcnamara /path/to/turmite-autoresearch` with commit `a9dfa4db41fd804621538207b652c955bd8db982` available to check both archived CSV files and rerun the digest-pinned Python checker against independently reconstructed full endpoints. This comparison uses no Rust snapshot dumper.

```lean
import Thirteen
open AtlasFrontier.Verified.LLLLLLRRRRLRL
#check positions_iff
#check paired_reads
#check repeats_iff
#check At291.certificate
#check half_lag
#check least_observation
#check any_rectangle
#check event_lags
#check four_onsets
#check Exit.census
#check Exit.dimensions
#check Exit.mirrored
#check Exit.archived
#check Exit.archived_dimensions
```
