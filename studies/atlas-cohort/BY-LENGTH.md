# How many endpoint readings does a count proof need?

[Length criterion](../../TurmiteInterop/VisitMass.lean) · [Search](RESIDUE-COST.md) · [Grouped comparisons](GROUPED.md) · [Lean results](ByLength.lean) · [Typed rows](by-length.csv)

For the first two [length-filtered proposals](spatial-length18.csv), **four and twelve symbol readings** suffice for the count argument once the drift, hull and endpoint boards are known. Lean also proves these costs are minimal among all comparison lists passing the length criterion under the full-hull pricing convention below. The two walks let us test how the smaller certificates affect verification time.

## Two primitive walks from blank

| Rule | Least lag | Drift | Position | Pose and turns | Observations | Rectangle |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| [LLLRRRLLRRRLRLRR](ByLength/Diagonal.lean) | 22,280 | (42, −42) | 5,359,046 | 5,359,047 | 5,359,050 | 5,359,133 |
| [LRLRLRRLLRLLLRRR](ByLength/West.lean) | 780 | (−8, 0) | 5,674,586 | 5,674,587 | 5,674,587 | 5,674,595 |

Both words are flexible. The four clock columns are earliest starts over all positive lags. The first rectangle follows the first repeating observations by 83 and 8 moves. Each replay starts from blank and ends one least lag after the **observation** onset. The blocks contain the departures in [5,359,050, 5,381,330) and [5,674,587, 5,675,367). The two replays certify 5,381,330 + 5,675,367 = 11,056,697 moves altogether, including 23,060 in these blocks. The hulls of consecutive departure windows form 168 and 16 constant runs.

All spatial periods here refer to shifts along the indicated primitive step. The ordered itinerary has least period 42 along (1, −1) and 8 along (−1, 0). In each case the visit counts, available phase sets and forced sites have the same least period. In [`spatial`](ByLength.lean), `ordered` supplies the itinerary result separately from the three laws in `Levels`.

## One comparison per walk

Write the drift as *dg*, with *g* primitive. A shift by *n* steps of *g* preserving counts must satisfy *d* ∣ *nP*, where *P* is the number of departures in the block. This follows by summing representatives before and after permuting their drift classes. See the [proof](../../TurmiteInterop/VisitMass.lean) and the [application to proposed tests](Sample418/Length.lean).

For the diagonal, gcd(42, 22,280) = 2, so the only proper positive divisor of 42 still possible is 21. For the westward walk, gcd(8, 780) = 4 leaves divisors 2 and 4. A mismatch at shift 4 excludes both. The westward walk serves as a control since the original test already used just this comparison.

A label represents its class modulo the **full** drift. In this table the labels themselves lie outside the initial departure hull. Every possible representative inside the hull is listed. At each endpoint add the phases at those physical cells. Each departure adds one modulo 16, so the difference of the sums gives the count modulo 16. A zero residue can hide a positive count.

| Walk | Label | Cells in hull | Initial sum | Final sum | Residue |
| --- | --- | --- | ---: | ---: | ---: |
| [Diagonal](ByLength/Length22280.lean) | (8, −168) | (92, −252) | 0 | 1 | 1 |
| Shift 21 | (29, −189) | (113, −273) | 0 | 0 | 0 |
| [West](ByLength/Length780.lean) | (0, −97) | (−272, −97), (−264, −97), (−256, −97) | 2 | 3 | 1 |
| Shift 4 | (−4, −97) | (−276, −97), (−268, −97), (−260, −97) | 0 | 0 | 0 |

## Why the cell costs are exact

[`Feasible`](ByLength/Model.lean) fixes the actual step and span and admits any finite list of comparisons satisfying the [length test](Sample418/Length.lean). Each queried class requires the [complete list of cells](ByLength/Queries.lean) in the first departure hull and the phase sum at both endpoints. Class lists may be shared across comparisons. Distinct physical cells are counted once, with two logical readings each. Classes missing the hull cost zero. These bounds apply only to full hull covers. Other methods could use different information, such as departure counts already stored by a replay. The separate [`comparison_bound`](../../TurmiteInterop/ComparisonCost.lean) theorem counts offsets in lists that supply modular mismatches for the required divisors. The cell costs below also depend on the geometry of the two walks.

[Every admissible list](ByLength/Lower.lean) must compare unequal residues at an offset divisible by the half span. At least one side contains an actual departure. The [geometry](ByLength/Geometry.lean) gives the rest of the lower bound.

* **Diagonal.** The closed hull is [82, 172] × [−281, −201]. A departure can move by (21, −21) or its negative and stay in the hull unless it lies in the southwest [82, 102] × [−281, −261] or northeast [152, 172] × [−221, −201] corner. The [certified piece hulls](ByLength/Corners.lean) miss both corners. An even multiple of the half span returns to the same class and cannot change its residue. For an odd multiple the opposite class therefore has a cell in the hull. Both classes cost at least one cell each.
* **West.** The closed hull is [−279, −254] × [−97, −82]. Both classes lie on the departure's row. Each residue modulo 8 occurs at least three times among 26 consecutive horizontal coordinates. Two distinct classes cost at least six cells.

The preceding table attains both bounds. The [controls](ByLength/Compare.lean) also prove exact minima when every proper divisor must be excluded by [comparisons alone](ByLength/Pairwise.lean). This costs **three cells instead of two** on the diagonal, even with unrestricted choice of representatives.

In that model a second comparison must have offset divisible by 14. Modulo 42, a mismatch then has shift 14 or 28. The excluded corners depend on the shift. At shift 14 the southwest corner has width 28 and height 14, while the northeast corner has width 14 and height 28. Shift 28 interchanges those dimensions. The certified piece hulls avoid all four regions. Thus both endpoints of this comparison cost at least one cell. A pair separated by 14 or 28 cannot be the same unordered pair as one separated by 21. At least three nonempty classes are needed. The [cheaper diagonal test](ByLength/Cheaper22280.lean) attains three by sharing one class across the comparisons and using an empty class at shift 30 to exclude divisor 6. On the westward walk the six-cell lower bound already applies and is attained in both models.

| Method | Diagonal pairs | Diagonal readings | West pairs | West readings |
| --- | ---: | ---: | ---: | ---: |
| [Original](spatial-probes20.csv) | 3 | 16 | 1 | 12 |
| [Cheaper representatives](spatial-probes18.csv) | 3 | 6 | 1 | 12 |
| [Length first](spatial-length-probes.csv) | 1 | 4 | 1 | 12 |

## A separate test for forced sites

The certified scan supplies a class with exactly **one departure** for each walk. The label (33, −136) has two possible cells in the diagonal hull. The label (5, −94) has three in the westward hull. The scan already proves both singleton counts, so none of those five possible cells needs an endpoint reading for this test. One visit still permits a nonzero phase in each case. Three visits force phase zero for the diagonal rule and five do so for the westward rule. The residues in the following table give lower bounds on the counts.

| Singleton label | Shift in primitive steps | Shifted class in hull | Initial sum | Final sum | Residue |
| --- | ---: | --- | ---: | ---: | ---: |
| [Diagonal](ByLength/Fixed22280.lean) (33, −136) | 21 | (138, −241) | 0 | 6 | 6 |
| Same | 14 | (131, −234) | 0 | 12 | 12 |
| Same | 18 | (135, −238) | 0 | 3 | 3 |
| [West](ByLength/Fixed780.lean) (5, −94) | 4 | (−279, −94), (−271, −94), (−263, −94), (−255, −94) | 12 | 20 | 8 |

The length constraint concerns counts. The forced-site proof checks **all** proper divisors again. In particular shift 18 covers divisor 6. [The fixed-site argument](Grouped/Forced.lean) and [divisibility chain](Short2000/Axis.lean) give all three levels. The shifted classes alone use 3 + 4 = 7 cells, disjoint from the eight cells used in the length-filtered count proofs. Running both arguments uses 16 + 14 = 30 endpoint readings. The forced-site route also recovers the count period independently.

## Does the shorter proof run faster?

[Measurements](by-length-timings.csv) on a shared M2 MacBook Air with Lean 4.37.1 used six rounds, each with a different permutation of the methods. Each trial ran a fresh one-thread Lean process with identical imports for its walk and synchronous elaboration. The [benchmark](benchmark_by_length.py) times the two proof commands for the covers, readings and resulting count criterion, including the cost checks. Timings exclude imports, trial definitions, blank replay, hull construction, the separate optimality and forced-site proofs, and writing build artifacts.

| Method | Diagonal median (ms) | West median (ms) |
| --- | ---: | ---: |
| Original | 324.7 | 193.7 |
| Cheaper representatives | 214.4 | 180.1 |
| Length first | 149.8 | 216.2 |

On the diagonal, the length method was fastest in all six rounds. West used the same cells throughout and showed a small slowdown with length filtering. Its median rose to 216.2 ms from 193.7 ms for the original and 180.1 ms for the cheaper selection. The measurements include differences in the trial lookups and criterion proofs. They support a local saving for the diagonal example, without establishing an end-to-end speedup for the proof campaign.

## Reproduce

From `studies/atlas-cohort` run the commands below. The first regenerates 696 Lean modules in memory, numerically replays the two walks with an extra cycle, audits the comparison tables and checks the saved benchmark design. The second adds the build, typed CSV comparison and axiom audit. Pass `--atlas /path/to/data/highways.csv` for pinned Atlas checks or `--fresh` to recheck the full import closure. The last command writes new measurements to a fresh file.

```sh
python3 -B verify_by_length.py --numerical
LEAN_NUM_THREADS=2 python3 -B verify_by_length.py
python3 -B benchmark_by_length.py --run /tmp/new-by-length.csv
```

```lean
import ByLength.Compare
open AtlasFrontier.ByLength

#check roster
#check passes
#check spatial
#check exact_levels
#check LLLRRRLLRRRLRLRR.count_period
#check LLLRRRLLRRRLRLRR.optimal
#check LRLRLRRLLRLLLRRR.optimal
#check LLLRRRLLRRRLRLRR.pairwise_optimal
```
