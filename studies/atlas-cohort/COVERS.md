# When two waiting tests are necessary

[Conditional theorem](TwoWait.lean) · [The 260 losses on a different walk](LOSS260.md) · [All 2,000 losses](wait-covers.csv) · [Earlier survey](WAITS.md)

Given the proposed entrance, at 360 starts on `LRLRLRRLRRRLLRL` two cells explain **every** interrupted test. One waiting test rules out the eastern cell. Another rules out the western cell. Every other waiting test accepts both as witnesses. So the two tests are individually necessary and jointly sufficient.

## The evidence from Lean

The proposed observation onset is *T* = 86,636,585. The lag is 260, the drift (2,−2). A multiplier *m* tests lag 260*m* and displacement (2*m*,−2*m*). A witness is a cell on the earlier board with an unequal partner inside the comparison of the swept rectangles. We compare the same physical cell across multipliers, allowing the copy number to change.

[Lean](TwoWait.lean) proves the statements below **conditional on the proposed entrance**. The [entry hypothesis](TwoWait/Rays.lean) specifies the local pose and forward field, the [exterior](TwoWait/Entrance.lean) with 46 boundary marks, and eight readings. Three are blank at (466,198) through (468,198). Five are the nonzero readings below. The mark list already requires ink at (470,198) and (514,154). Here we also specify their phases.

| Offsets from T | Absolute starts | Interrupted multipliers | Starts |
| --- | --- | --- | ---: |
| [5060,5310) | [86,641,645, 86,641,895) | 12, 13, 14 | 250 |
| [5320,5430) | [86,641,905, 86,642,015) | 11, 12, 13, 14 | 110 |

At **each** of these starts all multipliers ≥15 are still waiting for their first success. The interrupted tests have both earlier and later successes. The intersection of their witness sets consists of exactly the two cells in the first column. The following phases are read on two rays parallel to the drift. Neither ray can be reached by a future departure. The specified readings at the entrance therefore persist.

| Site | Earlier phase | Partner for 22 | Partner for 23 | Other waiting partners |
| --- | ---: | --- | --- | ---: |
| West (469,198) | 1 | (513,154) reads 4 | (515,152) reads **1** | 0 |
| East (470,198) | 1 | (514,154) reads **1** | (516,152) reads 0 | 0 |

Both sites lie in the original rectangle (copy zero) for all the tests in question. An equal pair cannot witness a disagreement in any copy. Equality removes a witness. Thus a subset of the waiting tests leaves **no** shared cell exactly when it contains **both 22 and 23**. This applies to infinite subsets too. In particular a search that stops at the first waiting multiplier, 15, would miss the loss.

### Why the proof is short

* [Window checking](GapBlank/Window.lean) restricts the marked test to a time interval. The [application](TwoWait/Tests.lean) checks every earlier start for each multiplier from 15 to 23 and handles the entire range from 24 on with one band. Smaller multipliers only need tests in the windows and a few earlier and later successes.
* In oriented coordinates (−*y*,*x*), a nonzero endpoint of a disagreement lies below and to the right of a mark, allowing equality on the edges. Applying the [envelope theorem](GapBlank/Envelope.lean) to the first two interruptions [confines the intersection](TwoWait/Edges.lean) to five cells on row 198.
* For the three blank cells the multiplier-12 partner must be blank. For the two remaining cells the same bounds leave just [three potentially nonzero partners](TwoWait/Rays.lean) at any multiplier ≥11. The prescribed phases determine which tests remove which witnesses.

The [ten intervening starts](TwoWait/Middle.lean) explain the break. Multiplier 11 becomes interrupted at 5310. Its original rectangle reaches only as far south as row 199. At 5320 that edge advances to row 198. During the ten starts the envelope bounds for 11 and 12 are disjoint, so the intersection is already empty before adding waits. This conclusion uses only the marked entrance. The [joined theorem](TwoWait.lean) identifies exactly the starts with a nonempty intersection throughout [5060,5430).

The proof leaves the rest of the walk and the blank replay to the entrance open.

## Numerical scope

The [previous survey](waits45.csv) has 2,000 starts with at least two interruptions at which adding the initial waits empties a nonempty intersection. For each such start, take the least number of waiting tests that suffice to empty it. The [new scan](scan_wait_covers.py) finds the following split.

| Walk | First wait suffices | Later single test suffices, first does not | Two needed |
| --- | ---: | ---: | ---: |
| [LLRRRLLRLRLLLRR](Ten/Waiting.lean) | 78 | 0 | 0 |
| [LLLRLRLRLLRRLLRL](LOSS260.md) | 260 | 0 | 0 |
| [LRLRLRRLRRRLLRL](TwoWait.lean) | 672 | 630 | 360 |
| Total | 1,010 | 630 | 360 |

Each [row](wait-covers.csv) gives the least singleton where one exists. For the two exceptional windows it gives the unique minimum pair. The [subsequent classification](LOSS1662.md) proves the remaining 1,302 losses conditional on the entrance, marked exterior and readings. It also determines every inclusion-minimal selection. The count of two as a maximum only concerns this survey.

The scan uses the [finite bound](WAITS.md#reproducing-the-numerical-evidence) separately for each walk. At that bound and beyond, the waiting status, inclusion of each candidate in the sweep and zero phase defect at its translated partner have stabilised in the proposed translating model. Repeating the last test cannot remove another site. An independent Python replay from blank uses the original coordinates. It checks the translating readings through the finite horizon and compares every rejection at the listed shared sites by enumerating physical copies. The finite checks use the old survey's interrupted sets and waiting schedules.

## Reproduce

From this directory use the following commands. The first regenerates the entrance numerically, checks dependencies and replays the new Lean modules. The second reruns the cover comparison and the independent finite replay. Use [the original audit](WAITS.md#reproducing-the-numerical-evidence) to check the underlying schedules and intersections.

```sh
LEAN_NUM_THREADS=1 python3 -B verify_two_wait.py --input --replay
python3 -B scan_wait_covers.py --direct
```

```lean
import TwoWait
open AtlasFrontier.LastFailure.TwoWait
#check Entry
#check phases
#check proposed
#check removal
#check exact_in_interval
```
