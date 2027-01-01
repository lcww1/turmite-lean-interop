# How few cells can certify a count period?

[Short note](RESULTS-WAITS.md) · [Library guide](../../docs/VisitResidues.md) · [Two blank proofs](GROUPED.md) · [Proposed comparisons](spatial-probes18.csv) · [Costs](spatial-cost18.csv)

For the 22,500-move period of `LLLLRLLLRRLRRLLL`, two cells, read twice each, prove that the visit counts have spatial period **36** along (1,1). This uses the certified drift, departure hull and endpoint boards. The rectangle, replay and translation proofs remain necessary.

## A worked certificate

Group departures modulo the **full** drift (36,36). The closed hull is [6,87] × [202,265]. For each class, list every translate of its representative inside this hull. Each departure advances a symbol by one modulo 16. The change in the sum of the listed phases therefore gives the count modulo 16, including when a symbol wraps.

| Representative | Cells to read | Initial sum | Final sum | Residue |
| --- | --- | ---: | ---: | ---: |
| (1,230) | none | 0 | 0 | 0 |
| (13,242) | (13,242) | 0 | 2 | 2 |
| (31,260) | (31,260) | 0 | 0 | 0 |

For the first class, the representative lies left of the hull and the next translate is already above it. The empty list is justified by geometry. For the third class the two zeros alone give no evidence of zero visits.

A shift by 12 identifies the first two classes. A shift by 18 identifies the last two. Both change a residue. Every proper divisor of 36 divides 12 or 18. If another shift preserved counts, its gcd with 36 would also preserve them. Thus the preserving shifts are exactly the multiples of 36. See [the two-cell proof](Sample418/Cheap.lean) and [its unconditional application](Sample418.lean).

The [original proof](GROUPED.md) used five diagonal cells. Reusing the central class above reduces this to two. Together with eight cells on the westward walk this is **20 endpoint readings instead of 26**. These numbers cover just the count comparisons. The separate proof about allowed phases and forced sites uses more information.

## Selecting the comparisons

The input to [the search](optimise_residues.py) is one departure block and its drift *dg*, where *g* is primitive and *d* positive. Charge a class a nonnegative cost of one for every physical cell in the closed departure hull belonging to it. Each such cell needs one reading from each endpoint. Search only among pairs with different residues modulo the word length. An endpoint with nonzero residue occurs in the block, so enumerating shifts from occupied classes in both directions suffices, including comparisons with empty classes.

For each prime *p* dividing *d*, we must rule out the maximal proper divisor *h = d/p*. A pair separated by a nonzero multiple of *h* modulo *d* rules out *h* and its divisors. This is necessary and sufficient for the [library criterion](../../TurmiteInterop/ResidueProbe.lean). Its relative offset in the cyclic group of order *d* has order *p*, so a single pair cannot cover two distinct maximal divisors.

Select one edge per prime, joining the two classes it compares. Such edges form a forest. In a cycle their signed offsets would sum to zero modulo *d*. Multiply by the product of all primes on the cycle except one. Only the omitted prime's term survives, a contradiction.

For a fixed root and subset of primes, the minimum price of a tree has two cases. A root with no edges costs just its own price. If the root is a leaf, remove its edge and solve at the other endpoint. The smaller tree cannot revisit the root, since that would yield a cycle. Otherwise split the branches into two nonempty subsets at the root, paying for the root just once. Disjoint prime sets prevent other shared vertices, since they would create a cycle. A forest is either one tree or a split into two smaller forests. Combining independently chosen forests can overcharge a shared vertex. This cannot lower the answer below a feasible cost, and the split into the components of an optimum incurs no overcharge. The code also recounts the distinct vertices of its returned solution.

This gives an optimum **within this pricing model**. It does not minimise replay time, proof size or reads for the stronger phase comparisons. It allows zero-cost geometric exclusions. The implementation handles one to three distinct prime factors, sufficient for the priced cases here. The optimisation is a computational result.

## The next 18 walks

For the 16 remaining walks with available short traces, the same model reduces the [earlier estimate](spatial-cost20.csv) from 106 to 74 cells, or 212 to 148 readings. Two longer traces lack a price. Their existing comparisons are retained with counts reduced modulo word length. Blank cells in the cost table mean unpriced.

[Lean](Sample418/Proposals.lean) checks the roster, 39 comparisons and divisor coverage. It proves the conclusion **if** the drift and listed residues are established. No walk joins the blank tally on the strength of these proposals. In the CSV, `before` and `after` refer to residues before and after a **spatial shift**, not phases at successive times.

## Using the number of departures

There is a further saving **outside the pairwise model**. Suppose a block of *P* departures has drift *dg*. If a shift by *n* steps along *g* preserves the count function then *d* divides *nP*. Indeed the shifted list of representatives must be a permutation of the original. On summing their coordinates the shift is *nP* steps and every correction to return to a representative is a multiple of the full drift. [Lean](../../TurmiteInterop/VisitMass.lean) proves this even for a nonprimitive step, provided the full displacement is nonzero.

A candidate maximal divisor *d/p* therefore needs a probe only if the prime *p* divides *P*. Any smaller divisor surviving the divisibility test lies below a surviving maximal divisor. Apply the same minimum-cost search to just these primes. This shortcut leaves the two proved examples unchanged. Their lengths 912 and 22,500 respectively are multiples of 8 and 36.

For the next walk, `LLLRRRLLRRRLRLRR`, *d* = 42 and *P* = 22,280. The primes 3 and 7 do not divide the block length. Only the half shift 21 remains. The proposed residues are 1 and 0, requiring two cells read twice. The proposed displacement and readings still need proofs.

| Selection on 18 walks | Comparisons | Estimated readings on 16 priced walks |
| --- | ---: | ---: |
| Original pairs | 39 | 212 |
| Minimum within pairwise model | 39 | 148 |
| Filter by block length, then minimise | 22 | 112 |

[Lean](Sample418/Length.lean) checks the shorter roster and proves sufficiency given the period, drift and residues. [All 18 rows](spatial-length18.csv) and [22 proposed comparisons](spatial-length-probes.csv) include the two unpriced walks, retaining the relevant original comparisons for those two. The savings concern the count argument only.

## Reproduction

Run from this directory with the data directory of the [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data).

```sh
python3 -B residue_view.py --output residues.html
python3 -B test_optimise_residues.py
python3 -B optimise_residues.py --atlas "$ATLAS_DATA"
python3 -B price_length.py --atlas "$ATLAS_DATA"
lake build Sample418.Length Sample418.Cheap
```

The offline viewer compares the three proofs and tests arbitrary shifts up to twice the span. Its [15 pairs of phases](residue-readings.csv) are exported by [Lean](Sample418Readings.lean) and compared during the [aggregate audit](verify_sample418.py). The small-instance test compares against exhaustive enumeration, including signed drifts. For the visit-class argument and attribution to Atharva Jillhewar and Tim McNamara see [NOTICE](../../NOTICE.md#visit-counts-and-atlas-census).
