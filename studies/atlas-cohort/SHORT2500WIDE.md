# Checking two long periods with rolling rectangle hulls

[Blank-board entries](Short2500Wide/Rows.lean) · [Exact clocks](short-2500-wide.csv) · [Sliding-window proof](Short2500Wide/Rolling.lean) · [Reproduction](verify_short2500wide.py)

Two [candidates](next-2500000.csv) have unusually long periods. Both begin on an all-zero board, at the origin facing north. Times count completed physical moves. An event records the cell, incoming heading and phase read before writing. Each row gives the earliest start of four distinct properties, allowing **any** positive lag.

| Rule | Least position lag | Drift | Positions | Poses and turns | Events | Rectangle |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [LLRLRRLLRLLLLLL](Short2500Wide/LLRLRRLLRLLLLLL.lean) | 790,488 | (−420, 420) | 1,297,742 | 1,297,743 | 1,299,436 | 1,302,005 |
| [LRLRLRLRRRRRLLL](Short2500Wide/LRLRLRLRRRRRLLL.lean) | 66,742 | (49, −99) | 2,041,978 | 2,041,979 | 2,041,991 | 2,051,395 |

In both cases the first passing McNamara rectangle is permanent at the least positional lag. There are 2,569 and 9,404 consecutive failures, respectively, starting at the event onset. The first rule takes 1,694 moves from positional to event onset. The second takes only 13 moves, then waits much longer for a rectangle.

Both literal turn words are primitive. Each has a translation class visited exactly once per period, so the minimum is one. Each admits an alternative rotation agreeing for that single visit. Both also attain the bound $1+2(|d_x|+|d_y|)$ on the number of consecutive constant runs of the departure hull. The [accounting theorem](Short2500Wide/Rows.lean) then gives zero simultaneous pairs of edge changes and no change at the final wrap for either walk.

## What Lean checks

1. [Sparse checkpoints](Short2500Wide/Sparse.lean) certify all 4,198,657 moves from blank, in 2,072 segments of at most 2,048 moves each. [Moving replay](../../TurmiteInterop/MovingReplay.lean) keeps one 16 × 16 tile active. Each endpoint comparison checks the complete stored board. The boundary checks compare positions, headings and final mismatched reads one lag apart. The [support lemma](Short2500Wide/Bounds.lean) checks which tiles of the earlier board can contain nonzero cells. A strip comparison then needs only 98 × 129 and 102 × 71 cells. Lean proves that these search panels cover every possible on-sweep discrepancy. The inventories contain 20 and 198 conflicts, respectively.
2. [Scan](Short2500Wide/Scan.lean) replays the period in the same segment checks that prove the endpoints. It returns the exact hull of each short piece and the count of visits to one specified translation class. The proofs use the actual departure lists internally. Only their summaries cross the segment boundaries.
3. [Hulls](Short2500Wide/Hulls.lean) and [Rolling](Short2500Wide/Rolling.lean) use the suffix of a period followed by the translated prefix. If the run of candidate starts is $[i,j)$ and the lag is $p$, the windows have union $[i,j-1+p)$ and intersection $[j-1,i+p)$. When these two blocks have the same hull, every intermediate window has that exact hull. Equality is checked independently at every run. The checker also verifies the prefix and suffix updates between neighbours, including the empty interval at each end. A run that fails the common-witness test would need further subdivision.
4. [Pruning](Short2500Wide/Prune.lean) checks a bounding rectangle containing all listed conflicts. If a panel is past the conflict rectangle on one axis and moving away, the whole sweep is clear. The [verified counts](Short2500Wide/Cost.lean) show the exact contact formula is needed for only 3 of 3,755 pieces and 16 of 1,681 runs in the first example, then 1 of 634 pieces and 35 of 297 runs in the second.
5. [Proof](Short2500Wide/Proof.lean) rules out every shorter translating lag. A possible copy count divides the lag and both displacement coordinates. In the first example their common divisor is 12. Every nonunit divisor is divisible by 2 or 3, and the scaled horizontal displacements at half and one third of the period are −476 and −426. Neither equals −420. In the second example the common divisor is one. Finally, [the rectangle schedule](LastFailure/Schedule.lean) and [the any-lag theorem](Short62/Spectrum.lean) convert the geometry into onset claims.

The two certificates use 3,755 and 634 pieces, including the checkpoint cuts. Their 1,681 and 297 runs require one forward and one backward update per run. A direct test of every run against every piece of two periods would inspect 12,624,310 and 376,596 pairs before short-circuiting. The rolling argument makes this part linear in the supplied runs and pieces. Conflict tests, replay and the other parts of the proof have separate costs.

### Cost observations

On a Ryzen 7 5700X with other jobs active, Lean 4.37.1 checked the rolling geometry modules in about 23 and 4 seconds, respectively. The first inventory pilot for the larger period compared 514 × 537 cells. We stopped it after about 530 seconds at roughly 5 GiB resident memory. The tile support proof and restricted inventory check together took 66 seconds. For the smaller period, an earlier clearance check was still running at 235 seconds when we stopped it. The directional test and remaining exact comparisons took about 1.5 seconds. These are elapsed times for individual modules under changing load. They exclude most of the blank replay and do not establish a speed ratio.

## Reuse and checks

Import only the relevant layer for a new application. The geometric lemmas do not depend on these two data sets.

```lean
import Short2500Wide
open AtlasFrontier.Short2500Wide
#check Rolling.sound
#check Scan.certify
#check LLRLRRLLRLLLLLL.entry.clocks
#check LRLRLRLRRRRRLLL.result.proof.rectangle
#check pruning
#check both
#check saturated
```

From this directory, use the pinned Lean toolchain. A low worker count limits peak memory.

```sh
python3 -B verify_short2500wide.py --numerical
LEAN_NUM_THREADS=2 python3 -B verify_short2500wide.py
```

The first command regenerates all 277 generated modules in memory, compares their bytes and checks both trajectories independently for two periods beyond the predicted event onset. It uses complex coordinates, individual cells and ordered sets of occupied coordinate values with multiplicities. The second command adds the Lean build, a byte comparison of the [typed export](Short2500WideExport.lean) and an axiom audit. Add `--atlas /path/to/data/highways.csv` to compare the eight identifying fields with the pinned file, or `--fresh` to recheck the entire import closure. The numerical option alone does not establish the infinite statements.

## Provenance

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) already reports the trajectories, least lags and first three onsets. It credits the Langton’s Ant Project for both whole-word mirrors, [volunteer 32,459, highway 1,684](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32459&fields=1023) and [volunteer 28,757, highway 1,516](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28757&fields=1023). The rectangle intervals were [numerical predictions](gap-scan.csv). This proof uses Tim McNamara’s [rectangle criterion](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py), Atharva Jillhewar’s visit classes and the existing project proofs. See [NOTICE](../../NOTICE.md).
