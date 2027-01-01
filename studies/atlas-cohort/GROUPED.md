# Counting drift classes from two boards

[Lean results](Grouped.lean) · [Two certified walks](grouped.csv) · [Reusable residue theorem](../../docs/VisitResidues.md) · [Original proposals](spatial-probes20.csv)

The two least expensive remaining [count probes](SAMPLE403.md#what-the-remaining-20-would-cost) give exact count periods of **8** and **36**. Thirteen physical cells suffice for the three count comparisons together. Eight further cells and the singleton already counted on each path give a stronger conclusion. On both walks **all four spatial periods agree**.

| Rule | Primitive step | Full drift | Ordered path | Visit counts | Allowed phases | Forced sites |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| [`LRLRLRRLLLRLRRRR`](Grouped/Axial.lean) | (−1, 0) | (−8, 0) | 8 | 8 | 8 | 8 |
| [`LLLLRLLLRRLRRLLL`](Grouped/Rising.lean) | (1, 1) | (36, 36) | 36 | 36 | 36 | 36 |

Only shifts along the indicated direction are considered. Each entry is the least positive number of primitive steps preserving that feature. A positive shift in this direction preserves the feature exactly when the entry divides the shift.

[Grouped.spatial](Grouped.lean) proves the ordered-path statement separately by applying [`ordered`](Short1600/Ladder.lean) to the certified plan. This asks whether the whole trajectory eventually translates by the chosen spatial shift at some positive time lag. [`Levels`](Short2000/Axis.lean) packages the other three comparisons. They hold sufficiently far along the full-drift translates of each site, with a threshold that can depend on the site. A phase is allowed if it reproduces the turns on all visits to that site. A forced site admits only the blank phase. The undirected drawing of visited edges is a separate question.

## From blank to the two snapshots

The temporal clocks below count physical moves from blank. The pose onset also gives the onset for the relative turns. The rectangle column allows any positive lag. [Every start](Grouped.lean) from that point on admits a passing rectangle.

| Rule | Position | Pose | Observations | Rectangle | Least lag | Failed starts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `LRLRLRRLLLRLRRRR` | 4,393,986 | 4,393,987 | 4,394,004 | 4,394,875 | 912 | 871 |
| `LLLLRLLLRRLRRLLL` | 4,386,832 | 4,386,833 | 4,386,833 | 4,386,898 | 22,500 | 65 |

The snapshots bracket the half-open departure block starting at observation onset and lasting one least lag. The end times are 4,394,916 and 4,409,333. The [sparse replay](../../TurmiteInterop/MovingReplay.lean) and [period scan](Short2500Wide/Scan.lean) verify 8,804,249 moves in 4,317 segments. Both words are primitive and flexible. Each minimum positive class count is one.

Both sliding hulls attain the run bound, with 17 and 145 runs. On the first walk a constant hull can lose an edge witness and acquire another within the run. The [generator](generate_grouped.py) subdivides runs until the departures common to all windows in each subinterval witness all four edges. The [rolling proof](Short2500Wide/Rolling.lean) uses 31 and 145 subintervals respectively and counts changes of panel. The subdivisions do not create spurious changes.

## Which endpoint readings matter?

Two cells belong to one class if their difference is an integer multiple of the **full drift**. For a representative `a`, intersect its class with the verified departure hull. Sum the phases at those cells at each endpoint. Each departure adds one modulo 16. Thus the final sum minus the initial sum, reduced modulo 16, gives the class count modulo 16.

The hulls are [−190, −157] × [127, 144] and [6, 87] × [202, 265], with endpoints included. A representative labels a class and can lie anywhere on the lattice. All five labels below lie outside their respective hulls. Only the listed cells inside the hull are read. For example, translating (0, 128) by 20, 21, 22 or 23 full drifts of (−8, 0) gives the four cells in the first row.

[Recover](Grouped/Recover.lean) checks distinctness and membership, requires a proof that the list covers all possible representatives, and applies [the grouped identity](Grouped/Residue.lean). An unused cell contributes the same phase at both times.

| Test | Representative | Cells in the hull | Initial sum | Final sum | Count mod 16 |
| --- | --- | --- | ---: | ---: | ---: |
| [West](Grouped/West.lean), base | (0, 128) | (−184, 128), (−176, 128), (−168, 128), (−160, 128) | 3 | 4 | 1 |
| Shift 4 | (−4, 128) | (−188, 128), (−180, 128), (−172, 128), (−164, 128) | 0 | 3 | 3 |
| [Diagonal](Grouped/Diagonal.lean), base | (0, 179) | (36, 215), (72, 251) | 13 | 26 | 13 |
| Shift 18 | (18, 197) | (54, 233) | 0 | 15 | 15 |
| Shift 12 | (12, 191) | (48, 227), (84, 263) | 8 | 23 | 15 |

Every proper divisor of 8 divides 4. Every proper divisor of 36 divides 18 or 12. The two shifted classes on the diagonal share a base comparison. The [study adapter](Sample418/Residue.lean) applies the library’s [count-period criterion](../../TurmiteInterop/ResidueProbe.lean). The five groups therefore need 26 endpoint reads. Unequal residues prove unequal counts even when the counts may exceed 15. The period conclusion is exact. The endpoint argument alone gives no upper bound on a count.

## Eight more cells settle the forced sites

[Forced](Grouped/Forced.lean) reuses a class with exactly one departure, established by the period scan. This is a statement about the count. The westward class labelled (1, 141) has four possible cells in the hull, even though the label itself lies outside. The diagonal label (32, 240) is its class’s only possible cell in the hull. A single possible cell can also carry many departures, as the count probe at (54, 233) illustrates.

One visit permits a nonzero phase for both rules. Five visits force phase zero, and additional visits preserve that constraint. A residue of at least five supplies the required lower bound. The same shifts now compare a flexible site to a forced site.

| Class with one departure | Shift | Shifted class in the hull | Initial sum | Final sum | Count mod 16 |
| --- | ---: | --- | ---: | ---: | ---: |
| (1, 141) | 4 | (−187, 141), (−179, 141), (−171, 141), (−163, 141) | 4 | 11 | 7 |
| (32, 240) | 18 | (14, 222), (50, 258) | 0 | 14 | 14 |
| (32, 240) | 12 | (8, 216), (44, 252) | 0 | 6 | 6 |

The [divisibility chain](Short2000/Axis.lean) puts the phase period between the count period and the forced-site period. This second proof also recovers the count result independently of the original five groups. The 42 reads across both proofs refer only to the residue comparisons after the replay, hull and singleton have been established.

## Reuse and verification

From `studies/atlas-cohort` run the following. A cold build includes both blank replays and the spatial screen dependencies.

```sh
python3 -B verify_grouped.py --numerical
LEAN_NUM_THREADS=2 python3 -B verify_grouped.py
```

The numerical check regenerates 558 Lean modules in memory. It independently replays both walks with a cell dictionary, checks two periods from the observation onset and groups positions by horizontal residue and transverse coordinate. The full command adds the Lean build, the [typed export](GroupedExport.lean) comparison and an axiom audit. Supply `--atlas /path/to/data/highways.csv` to check the pinned Atlas records or `--fresh` to recheck the full import closure. Finite replay alone cannot establish an infinite highway.

```lean
import Grouped
open AtlasFrontier.Grouped

#check recover
#check no_reduction
#check LRLRLRRLLLRLRRRR.count_period
#check LLLLRLLLRRLRRLLL.levels
#check spatial
#check passes
```

## Attribution

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) records the trajectories, least lags and first three clocks. It credits the Langton’s Ant Project for [volunteer 62,570, highway 2,667](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62570&fields=1023) in the literal spelling and [volunteer 58,607, highway 2,551](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58607&fields=1023) in the whole-word mirror. The [rectangle predictions](gap-scan.csv) and [count probes](spatial-probes20.csv) preceded these blank proofs. The argument uses Tim McNamara’s [rectangle criterion](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py) and the visit-class work of Atharva Jillhewar and Tim McNamara credited in [NOTICE](../../NOTICE.md#visit-counts-and-atlas-census).
