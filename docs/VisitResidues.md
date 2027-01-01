# Counting visits from two boards

[Lean module](../TurmiteInterop/VisitResidues.lean) · [Two small examples](../Tests/VisitResidues.lean) · [A 790,488-step application](../studies/atlas-cohort/SAMPLE403.md)

Suppose the endpoints of a long block are already verified. Can we rule out a proposed spatial period without listing the entire path again? Each departure increases the symbol at its cell by one modulo the word length. Thus two board snapshots retain some information about all the intervening departures.

```lean
import TurmiteInterop.VisitResidues
open TurmiteInterop Itinerary

example {w : Word} {s : State} {v z : Cell} {N n : Nat}
    (valid : Valid w s)
    (only : ∀ i < n, driftKey v (pos w s (N+i)) = driftKey v z →
      pos w s (N+i) = z) :
    ink w s (N+n) z = (ink w s N z +
      ((block (pos w s) N n).map (driftKey v)).count (driftKey v z)) % w.turns.length :=
  Residue.isolated valid only

#check Residue.grouped
```

## How to use it

Group sites by the **whole displacement** `v`. For example, with `v = (−420,420)`, adjacent sites on a diagonal need not belong to the same class. Use `[N,N+n)`, counting the first departure and excluding the arrival at the end.

1. Pick a class and prove which representatives can occur in the block. A verified rectangular hull often suffices. If there is at most one possible representative, use `Residue.isolated`. The initial state can be any valid tape.
2. For several representatives use `Residue.grouped`. Supply a list without duplicates and show that, at each departure, list membership is equivalent to having the chosen key. The endpoint sums agree modulo the alphabet length after adding the class count. The proof allows any number of wraps. It needs neither a translating orbit nor a blank start.
3. To disprove a proposed shift, find two classes it identifies whose count residues differ. Equal residues alone cannot establish equal counts. In particular, a cell returning to zero may have been visited many times.

The [two regression tests](../Tests/VisitResidues.lean) exercise a seeded cell wrapping to zero and two distinct cells of one class. Run `lake build Tests.VisitResidues` from the repository root. The [study adapter](../studies/atlas-cohort/Sample403/Residue.lean) connects the library theorem to TurmiteLean snapshots and converts a finite set of unequal residues into a least spatial period.

## A standalone least-period test

Import [TurmiteInterop.ResidueProbe](../TurmiteInterop/ResidueProbe.lean) to turn those differences into a period proof. This module works with a specified step, which need not be primitive. It makes no assertion about shifts in other directions. The imports require only Lean and this package. The [worked examples](../Tests/ResidueProbe.lean) include a seeded cell, an unused representative, a decreasing phase sum and a negative displacement.

```lean
import TurmiteInterop.ResidueProbe
open TurmiteInterop Itinerary
#check Residue.from_boards
#check Residue.least
#check Residue.count_period
```

* Use `Residue.from_boards` on each list of possible representatives. This gives a count modulo the alphabet size directly. `Residue.net k m n` computes the change from initial sum *m* to final sum *n* in arithmetic modulo *k*. Subtracting natural numbers first would lose a wrap when *n* is smaller. Use a positive base, guaranteed by the nonempty word. Lean defines `net 0 m n` as *n*.
* Fix a step vector *g* and a positive span *d* with nonzero full displacement *dg*. For each proper divisor *t* of *d*, give a multiple *k* of *t* and a site whose residue changes when shifted by *kg*. One comparison can cover many divisors. The modulus may vary between comparisons. Supply the equality `scale g d = v` and a proof that the full displacement is nonzero. [Two applications](../studies/atlas-cohort/GROUPED.md) use just shift 4 for span 8, and shifts 12 and 18 for span 36.
* `Residue.count_period` proves that a shift of *n* steps preserves **exact integer counts** if and only if *d* divides *n*. A smaller period would make its greatest common divisor with *d* a period, contradicting a probe. The more general `Residue.least` takes any natural-valued function with a certified full period.

For a finite list this concerns the count function on drift classes. To identify that function with eventual counts on an infinite walk, also prove translation and use [VisitCount](../TurmiteInterop/VisitCount.lean). The Atlas [adapter](../studies/atlas-cohort/Sample418/Residue.lean) performs this step for blank walks.

For a worked example, [two cells read at two times](../studies/atlas-cohort/RESIDUE-COST.md) suffice to prove a count period of 36 once the hull and snapshots are available. The corresponding [Lean proof](../studies/atlas-cohort/Sample418/Cheap.lean) uses an empty class and reuses a nonempty class.

## A shortcut before reading either board

```lean
import TurmiteInterop.VisitMass
open TurmiteInterop Itinerary
#check Residue.mass
#check Residue.count_period_of_mass
```

Let the list contain *P* departures, including duplicates. If shifting by *n* steps preserves class counts and the full nonzero displacement is *d* steps, then **d divides nP**. To see this, assign each departure its canonical representative modulo the full drift. Translation permutes this list of representatives. Summing along a nonzero coordinate before and after translation cancels the representatives and leaves *nP* steps equal to an integer multiple of *d* steps. This works for signed, axial and nonprimitive steps. [VisitMass.lean](../TurmiteInterop/VisitMass.lean) formalises the argument.

Use `Residue.count_period_of_mass` with a list of known length. It only asks for residue comparisons on proper divisors *t* with *d* dividing *tP*. For example, the [vertical test](../Tests/ResidueProbe.lean) proves that the count period of any list of length 13 is eight in the direction (0,−1) for full drift (0,−8), with no board reads. [The Atlas application](../studies/atlas-cohort/RESIDUE-COST.md#using-the-number-of-departures) also shows how this test can complement a small number of readings.
