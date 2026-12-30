# How late can rectangle gaps return?

[Lean entry point](GapReturn.lean) · [Earlier schedules](GAP-TYPES.md) · [Prior work and attribution](REVIEW24504.md) · [Audit](verify_gap_return.py)

**On seeded boards the return can be arbitrarily late.** For a single primitive word, moving one unread mark lets us prescribe the multiplier at which a gap returns. The head follows the same path and reads the same phases at every time. On the blank Atlas walk called **Four**, a separate theorem identifies exactly which additional cells matter for large rectangles. Its entrance remains conditional.

We use [Tim McNamara’s translated-cycler test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). A **gap** is a run of failed starting times with a success on each side. An initial wait does not count. These failures concern the rectangle test. Motion continues to translate. [McNamara’s exact-footprint discussion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) credits Hao Ke and others on the distinction between the read set and its enclosing box. We make no priority claim for that observation, the test or the underlying highways.

## One mark prescribes the return multiplier

Start `LLR` at the origin facing north. For any integer *n ≥ 3*, start with phase one at **(−1−n, −2)** and zero elsewhere. Time counts completed moves. The [seed proof](GapReturn/Seed.lean) shows that the additional mark never changes any observation. As on the [blank walk](FINAL-R.md), every possible positive rectangle lag has the form *18m*, with drift *(−m,−m)*. These are **all** the successful starting times, including both endpoints.

| Multiplier | Successful starts |
| --- | --- |
| 1 | 39–51 and 56 onward |
| 2 through *n−1* | 56 onward |
| *n* | 56–69 and 74 onward |
| Greater than *n* | 74 onward |

Thus *n−2* consecutive gapless multipliers separate the gaps at multipliers 1 and *n*. For example, a mark at (−41, −2) gives 38 gapless multipliers and a return at 40. The [classification](GapReturn/Classification.lean) proves the table for every *n* and every lag, displacement and start, allowing any rectangle size. The only initial-board assumption is the specified seed. Whether arbitrarily late returns occur across primitive **blank** walks remains open.

For the geometry, reflect both axes and write the start as *39 + r + 18k*, with *0 ≤ r < 18*. A one-period hull has right edge *k* until residue 13, then *k+1*. Its lower edge is *k+1* until residue 17, then *k+2*. Multiplying the lag by *m* adds *m−1* to the right edge. At multiplier *n* the reflected mark *(n+1, 2)* enters the box at 70 and drops below it at 74. [Lean also checks every forward copy](GapTypes/Edges.lean).

The earlier [fixed-lag construction](LAST-FAILURE.md) places a mark on a different line and varies the **number** of gaps at lag 18. A [corollary](GapReturn/Remote.lean) explains why a bounded neighbourhood can mislead. For any *N*, two walks agree on every observation and every phase at every time throughout the half-plane *x ≥ −2−N*. Both pass at 69 and 74, yet one fails throughout 70–73 and the other passes. A distant copy of the panel matters.

## Four from a local entrance

Take `LLRLRLRLRLLRLRRL` with drift *d = (3, −3)* and period 310. The [entrance hypothesis](GapTypes/Four.lean) specifies the pose and phase field at time *T* on the forward sweep of the panel *B = [−89,−77] × [−296,−279]*. Write *Sweep(B,d)* for the union of *B + jd* over integers *j ≥ 0*. The numerical candidate is *T = 43,314,596*. Lean does not prove this entrance from blank here.

**Which extra cells matter?** At offset *i ≥ 1,240*, take the tight hull *V* of the next *310m* departures for any *m ≥ 1*. Given the local entrance, success is equivalent to every cell of

```
Sweep(V, m d) ∖ Sweep(B, d)
```

being blank at *T*. This [exact exterior criterion](GapReturn/FourExterior.lean) requires no inventory of marks elsewhere. At multiplier 40 and offset 4,494 the new panel is [−45,81] × [−453,−323] and its stride is (120,−120). All local conflicts are at or above *y = −291*. From cycle four onward every departure is at or below *−292*. Within the original sweep the one-period agreement can then be iterated. Outside it the forward rays never re-enter and remain unread. A nonzero phase on such a ray would have to repeat forever, contradicting finite support. The [general theorem](GapReturn/Exterior.lean) states the geometric and phase hypotheses independently of Four.

## Which marks force the three interruptions?

Even without knowing any successful starts, one nonzero entrance cell in each row below suffices to force the entire corresponding interval of failures. To characterize a **gap**, assume successful starts immediately before and after the specified interval. Under these two hypotheses and the local entrance the middle column is necessary and sufficient. A marked ray at *z* means that some *z + jmd*, including *j = 0*, has nonzero phase at *T*.

| Multiplier and failed offsets, inclusive | Exact obstruction with the two bracketing successes | Further successful offsets that reduce rays to their first cells |
| --- | --- | --- |
| 40, 4,494–4,647 | Marked ray at (81, −323) | 16,894 |
| 41, 4,804–4,959 | Marked ray at (87, −327), **or both** rays at (87, −326) and (88, −327) marked | 17,514 and 17,668 |
| 41, 5,232–5,267 | Marked ray at (91, −329) | 17,942 |

At 4,494 the two bracketing boxes cover the target box except for (81, −323). At 4,804 the uncovered cells are (87, −326) and (87, −327). By 4,958 they are (87, −327) and (88, −327). This explains the two possible mechanisms in the middle row. The [comparison proof](GapReturn/Windows.lean) applies to any translating observation tail. [Four’s interval proofs](GapReturn/Four.lean) check every intervening start. A success exactly one lag after a tested box excludes all positive copies of its unread cells, giving the [single-cell tests](GapReturn/Marks.lean) in the last column.

A direct numerical replay found **phase two at all five cells**, including both alternatives to the common obstruction at multiplier 41. On that simulated entrance, either the common mark or the other two marks suffice to explain the whole first gap at multiplier 41. The numerical evidence leaves the Lean premises explicit. These local tests do not establish the absence of other gaps. See [the full conditional schedules](GAP-TYPES.md) for that stronger conclusion under additional hypotheses.

## Reproduction and reuse

From `studies/atlas-cohort` run

```sh
python3 -B verify_gap_return.py
python3 -B verify_gap_return.py --numerical --fresh
```

The default audit builds the library, checks the axioms of 37 declarations, tests a deliberately wrong hull and compares 3,115 seeded rectangles with direct simulation. The numerical option also replays Four from blank, reconstructs the entrance and checks the 346 failed offsets, six neighbours and four later successes.

Another 19 tests edit the simulated boards at selected starts. For example, clearing (81, −323) and marking (201, −443) preserves the neighbouring successes and defeats the box at 4,494 through its next copy. This synthetic edit also defeats the later box at 16,894. It illustrates why that further success appears in the single-cell test.

The fresh option rechecks the dependency graph with Lean’s kernel. To recheck just the new modules against existing imports, run `lake env leanchecker --verbose GapReturn`.

In a separate check, Golly 5.0 RuleLoader, the pinned Swift TurmiteCore and the audit simulator agreed on all nonzero phases and the complete head pose at 24 seeded LLR endpoints. For *n* equal to 3, 40 and 257, we checked moves 69, 70, 73 and 74 and the corresponding endpoints *18n* moves later. This was an endpoint comparison only. The repository audit requires neither Golly nor Swift.

```lean
import GapReturn
open AtlasFrontier.LastFailure

#check GapReturn.all_rectangles
#check GapReturn.unbounded_return
#check GapReturn.exterior
#check Four.exterior40
#check Four.gap41first
#check Four.mark40
```
