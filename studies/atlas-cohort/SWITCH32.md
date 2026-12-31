# Three moves around a northwest corner

[Short note](RESULTS-SWITCH32.md) · [Library theorems](../../docs/DoubleLoss.md) · [32 records](losses32.csv) · [Scope](REVIEW-SWITCH32.md)

The blank walk for `LLLRLLRRLLLLRRR` reaches (182, 354) facing south at move **33,554,432**. Of the 32 extreme sites then present, two share the last loss time. The final three moves form the shortest possible walk from the remote site to a joint loss.

## Which points are being counted?

The reached set includes the head at clock *t*. In the northwest order, a site drops out when another reached point is at least as far west and at least as far north. The corresponding sign changes give three other orders. A loss in any specified order is permanent, even if the site is later visited or repainted.

[Switch32.checkpoint](Switch32.lean) connects the full decoded tape and the departure guard to blank. [Step32.complete](Switch32/Checkpoint.lean) identifies each [frontier list](Switch32/Frontiers.lean) with all its actual extreme sites and their integer counts of earlier departures. The lists are disjoint here.

| Order | Sites | With three departures | First loss | Last loss |
| --- | ---: | ---: | ---: | ---: |
| Northwest | 8 | 7 | 34,442,402 | 34,465,562 |
| Southwest | 3 | 3 | 34,447,151 | 34,449,287 |
| Southeast | 16 | 16 | 34,454,540 | 34,459,696 |
| Northeast | 5 | 5 | 34,459,997 | 34,463,001 |

Compared with [move 25,165,824](SWITCH24.md), the entire northeast list translates by (22, 22) and the southwest list by (−20, −20), including the counts. Only parts of the other lists translate. The northwest gains one site overall and the southeast gains four. This is a comparison of snapshots. It establishes no periodicity.

## How the last two sites disappear

The first 30 losses occur on 30 different moves. From clock 34,465,130 through 34,465,561 inclusive, precisely A and C survive **among the original sites in their original orders**. Other sites can join the frontier. These four states explain the tie.

| Clock | Head | Position | Incoming | Phase read | Next turn |
| ---: | --- | --- | --- | ---: | --- |
| 34,465,559 | A | (−264, 543) | West | 2 | L |
| 34,465,560 | B | (−264, 542) | South | 7 | R |
| 34,465,561 | C | (−265, 542) | West | 3 | R |
| 34,465,562 | D | (−265, 543) | North | 0 | L |

B lies inside the corner. Revisiting C leaves the reached set unchanged. D is new, one cell west of A and one cell north of C. It replaces both. Every other northwest extreme remains, and the other three orders are unchanged. The recorded phase at D comes from its first visit.

[Loss32.prior](Sweep32.lean) gives the full lists of visits before D is reached.

| Site | Visit clocks before the joint landing |
| --- | --- |
| A | 32,687,411 · 32,687,415 · 34,465,559 |
| C | 32,687,393 · 32,687,397 · 32,687,401 · 34,465,561 |

The checkpoint count at A is **two**. It changes to three at 34,465,560. C still has three earlier departures when the head arrives at 34,465,561. Its fourth departure ends at D. The [first-change bound](../../docs/ExtremeVisits.md) applies at C while it is extreme. On the next clock C has four departures and has ceased to be extreme. At 34,465,579 the head first returns to A after the loss, now facing east and reading phase three.

## What the proofs check

[Loss32.order](Sweep32/Census.lean) distinguishes **32 site records from 31 loss times**. The two last records have the same source and landing. The CSV fields `count` and `prior` count departures at the census and immediately before the landing respectively. The latter is three in every record. Thirty-one records describe losses on departure from the site itself.

For each record, [Loss.witness](Sweep27/Check.lean) checks the pre-landing snapshot, the source, phase, extremality and next point. Extremality at the census and immediately before loss implies it at every intervening clock. The new point rules it out forever afterwards. This works even when the count changes. [Loss32.departures](Sweep32.lean) proves the exact count throughout the surviving interval. The rank argument also excludes missing visits from the [earlier lists](Switch32/Entries.lean).

[Joint.count](../../TurmiteInterop/DoubleLoss.lean) gives a separate derivation of C’s count using the odd gap of three. For a contrasting even gap, [Twins](Sweep32/Twins.lean) proves that moves 52 and 53 each remove a different pair in the southeast order. At 52 the departing site (0, −1) has three earlier departures. Its replacement (0, −2) departs on the very next move with zero. This attains the universal bound of two consecutive pairs. In fact [DoubleStep.counts](../../docs/DoubleLoss.md#two-consecutive-pairs-fix-both-counts) forces precisely this sequence of counts whenever the same word produces two such losses in a row, regardless of which corner is involved.

```lean
import Sweep32
open AtlasFrontier.SwitchGuard

#check Twins.census25
#check Twins.loss26
#check Twins.from_pair
#check Switch32.checkpoint
#check Switch32.each
#check Loss32.correct
#check Loss32.sharp
#check Loss32.last
#check Loss32.departures
#check Loss32.joint
#check Loss32.update
#check Loss32.unchanged
#check Loss32.prior
#check Loss32.return17
#check Loss32.join_tail
```

## Can three departures at every extreme prevent a loss from elsewhere?

No. On this same walk at clock **25**, all six extremes have exactly three departures. [Twins.census25](Sweep32/Twins.lean) proves these lists exhaustive by checking all 26 positions, including the initial one.

| Order | Extreme sites at 25 |
| --- | --- |
| Southwest | (−1, −1) |
| Northwest | (0, 1) and (−1, 0) |
| Southeast | (1, 0) and (0, −1) |
| Northeast | (1, 1) |

[Twins.loss26](Sweep32/Twins.lean) proves that the head at (−1, 0) moves north to (−1, 1). Both northwest sites drop out. Even knowing that **every** extreme has reached the departure bound cannot rule out a remote loss on the next move. This is relevant to the forecast at 41,943,040. A proof that those sites are all lost on their own departures will need more information.

## How far the blank proof reaches

The [new prefix](generate_switch32.py) starts at 29,136,120, the end of the previous sweep. It covers 4,418,312 moves. The [continuation](generate_sweep32.py) adds 911,130 to reach D. The separate [17-move check](Sweep32/Square.lean) tests the return. The complete continuation checkpoint stays at D.

From D there are **27,121,894 moves** to the proposed cut at 61,587,456. The existing 769,736-move [terminal approach](SwitchGuard/Handoff.lean) still needs its input. `Loss32.remaining` expresses the residual obligations and `Loss32.join_tail` accepts any verified segment passing the endpoint test. Equality to the proposed full snapshot is sufficient. The later northeast and southwest rectangle interruptions remain conditional. Losing a place in a reached-set frontier and failing a translated-rectangle test are different events.

Run `python3 -B verify_switch32.py --numerical` here to compare the sources, independent walk and checked proof statements. See the [verification guide](../../docs/Verification.md#two-successive-joint-displacements-and-the-32-site-census) for the smaller targets and the optional second pass.
