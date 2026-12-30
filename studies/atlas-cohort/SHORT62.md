# The departure just before a highway begins

[Interactive replay](short62.html) · [62 verified rows](short62-verified.csv) · [Lean census](Short62.lean) · [Review](REVIEW35252.md) · [Progress](PROGRESS.md)

**All 62 short candidates have unconditional Lean proofs from blank.** In 31 cases four distinct times govern the onset of translating positions, poses, full observations and a successful rectangle. In 16 the rectangle succeeds at the first full observation. What makes these 16 different?

One cell always carries a discrepancy, namely the cell left immediately before observations settle. If the tight box contains it, the rectangle must fail. If the box omits it, the walk has a stronger bound on the number of runs of identical boxes, whether the test succeeds or fails. Thirteen examples show why omitting the cell alone cannot ensure success.

## The sample and the clocks

The [frozen shortlist](short-62.csv) contains the 62 then-unproved spellings outside both the prefix cohort and the 886-member frontier for which the catalogue’s full onset *T* plus least lag *p* is at most 5,000. We took the first 13 with *T + p* at most 1,000 as a [separate pilot](Short62/Pilot.lean). Each clock counts moves already made. The ant begins at the origin facing north. Each move reads a phase, turns, increments that phase cyclically and advances.

Write *A* for the first start from which the positions translate, *H* for the corresponding pose onset including heading and *T* for the onset including the phase read before writing. Relative turns repeat from *H*. For any positive lag *q*, the [spectrum theorem](Short62/Spectrum.lean) gives the following equivalences on these blank walks.

* Positions translate from *S* exactly when *S ≥ A*, *q = mp* and the drift is *md*, for an integer *m ≥ 1*.
* For poses replace *A* by *H = A + 1*. For relative turns only the start and lag conditions apply.
* For full observations replace *A* by *T*. No longer lag brings forward any of these three clocks.

The fourth clock *R* is the first start where some lag and drift pass Tim McNamara’s translated-cycler rectangle condition. A box enclosing all departures in the block must have agreement on its full forward sweep. For these 62 walks the successful starts are **exactly the integers from R onwards**, both at the least lag and when some lag is allowed. Reduction of a successful multiple to the least lag uses the already established translating observations. Simultaneous success at every multiple is a separate question, as [the multiple-gap study](GAP-TYPES.md) illustrates.

| Lean census | First 13 | All 62 including pilot |
| --- | ---: | ---: |
| Moves through *T + p*, summed | 10,003 | 136,354 |
| Departures in one period, summed | 3,004 | 19,880 |
| Observation later than pose | 8 | 39 |
| Rectangle immediate at *T* | 4 | 16 |
| Four distinct clocks | 7 | 31 |
| Rectangle delayed more than *p* | 0 | 2 |
| Runs of identical tight boxes | 158 | 885 |
| Sum of general upper bounds | 165 | 918 |
| General bound attained | 6 | 29 |

All 62 turn words are primitive. At the minimum of 1, 2, 3 and 4 visits to an occupied displacement class there are respectively 51, 8, 1 and 2 words. Each has a verified least positive phase offset agreeing for that number of visits. Thus all 62 paths are **flexible**. Varying the initial tape while retaining the same positions and starting pose can realise every positive multiple as the least observational lag, or remove observational periodicity. This statement allows infinite tapes. The concrete blank path itself has least observational lag *p*.

### Cases worth inspecting

| Rule | *p* | Drift | *A* | *H* | *T* | *R* | *R − T* |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| [LLLLRLRRLLR](Short62/LLLLRLRRLLR.lean) | 148 | (-2, -2) | 308 | 309 | 309 | 310 | 1 |
| [LLLLLRLLLLRLRLRR](Short62/LLLLLRLLLLRLRLRR.lean) | 594 | (7, -3) | 956 | 957 | 958 | 1,307 | 349 |
| [LLLLLLLLRLLLRLLR](Short62/LLLLLLLLRLLLRLLR.lean) | 380 | (-2, 2) | 1,266 | 1,267 | 1,644 | 1,716 | 72 |
| [LLLLLRLLLRRLLRRL](Short62/LLLLLRLLLRRLLRRL.lean) | 324 | (2, 2) | 2,056 | 2,057 | 2,075 | 2,420 | 345 |
| [LLRRRLRLRLRLLLRL](Short62/LLRRRLRLRLRLLLRL.lean) | 688 | (-6, 6) | 1,951 | 1,952 | 1,956 | 2,509 | 553 |
| [LLRRRLRLLRLLLRL](Short62/LLRRRLRLLRLLLRL.lean) | 558 | (-7, -7) | 2,857 | 2,858 | 2,858 | 3,261 | 403 |
| [LLRRRLLLLLRLR](Short62/LLRRRLLLLLRLR.lean) | 50 | (1, -1) | 4,107 | 4,108 | 4,108 | 4,159 | 51 |

The largest pose-to-observation wait is 377 moves. A different rule gives the 553-move rectangle wait. Neither maximum is a claimed global bound. The lag-558 case confirms the earlier 403-move forecast alongside the [final-R comparison](FINAL-R.md). The lag-594 case has a 349-move delay despite omitting the preceding departure.

## Why the preceding departure matters

Let *T > 0* be an exact full-observation onset at a positive lag *p* with nonzero displacement *d*. Write *B(s, x)* for the board at move *s* and cell *x*, *x(s)* for the head position and *z = x(T − 1)*. The [predecessor theorem](Short62/Predecessor.lean) gives

> *x(T + p − 1) = z + d* and *B(T + p, z + d) ≠ B(T, z)*.

The matching headings at *T* and *T + p* determine the two incoming steps. Subtracting them aligns the preceding departures. Suppose their just-written phases agreed. The cyclic increment is invertible, so the previous reads would agree too. Those reads determine identical turns. Undoing the turns gives equal previous headings. This would extend the observation agreement one step earlier.

Let *U* be the least axis-aligned box enclosing the *p* departures starting at *T*. It contains *z + d*, the final departure. Its relationship with *z* separates three cases.

| Position of *z* | Pass at *T* | Fail at *T* | Reason |
| --- | ---: | ---: | --- |
| Inside *U* | 0 | 33 | Every covering box contains this discrepancy. |
| Outside *U* | 16 | 13 | The discrepancy misses the entire forward sweep. A failure requires a different cell. |

For the second row, if *z* lay in a later copy then *z − kd* and *z + d* would both lie in *U* for some *k ≥ 0*. Every coordinate interval would contain *z*, a contradiction. [Lean extracts a distinct conflict](Short62/Other.lean) from failure in this case. At an immediate success the displacement must also have a strictly positive component along the incoming heading. Indeed, the step from *z* enters the box and *z + d* is inside. No primitivity assumption is needed for these arguments.

### A sharper run bound

Slide the period window by one move at a time. Count maximal linear runs of equal tight boxes for offsets 0 through *p − 1*. Each side moves monotonically in its drift coordinate. Over *p* transitions the total variation of all four sides is *2(|dₓ| + |dᵧ|)*. This gives the [general bound](LastFailure/Complexity.lean) of one plus that quantity.

When *z* is outside the first hull, the last window in the list starts at *z + d*, but the next hull is *U + d* and omits that cell. One change therefore occurs across the wrap, outside the transitions counted within the list. The [exterior bound](Short62/Immediate.lean) drops the extra one. It applies even when another cell obstructs the rectangle. **All 29 exterior cases attain the sharper bound.** Of the 33 interior cases, 29 attain the ordinary bound and four fall short by one. The resulting sum of bounds is 889. The 885 actual runs use 889 proof spans because changes of edge witness split some runs on the two vertical paths. The equality of these two counts of 889 is incidental.

## How a proof is checked

1. [Generated segments](generate_short62.py) propagate the literal word from blank to *T + p*. A [paired replay](Short62/Boundary.lean) checks the earlier poses in order and the failing boundaries.
2. The [inventory](LastFailure/Inventory.lean) checks phase differences on the two snapshots and excludes them on all departure rays. This proves the infinite tail. The [classification](LastFailure/Visit.lean) checks least lag and uses the library’s [grouped visit counts](../../TurmiteInterop/GroupedVisits.lean).
3. For offsets *a ≤ j < b*, let *c* be the first successful cycle of a verified profile row. For a proposed delay *h*, check *h ≤ a + pc* and, if *c > 0*, *b + p(c − 1) ≤ h*. These test the earliest success and one past the last failure in that row. [Theorem final_interval](Short62/Proof.lean) proves that together the checks give the exact threshold for every offset and cycle. There is no assumption *h ≤ p*.
4. [Records](Short62/Diagnostics.lean) link the first box, preceding cell and heading to the proved walk. The [census](Short62.lean) checks distinct spellings, counts, maxima and the sum of 4,832 failed starts from the observation clocks up to the first successes.

## Reuse

From `studies/atlas-cohort`, build one case with `lake build Short62.LLRRRLRLRLRLLLRL Short62.Spectrum`. The other 61 certificates are unnecessary for this import.

```lean
import Short62.LLRRRLRLRLRLLLRL
import Short62.Spectrum
open AtlasFrontier.Short62 AtlasFrontier.LastFailure

example (s : Nat) :
    (∃ q d, Good LLRRRLRLRLRLLLRL.band.word s q d) ↔ 2509 ≤ s :=
  LLRRRLRLRLRLLLRL.proved.any_rectangle s
```

Use `import Short62.Pilot` for the first 13 or `import Short62` for the census. The [reproduction guide](REVIEW35252.md) includes the external checks and source attribution.
