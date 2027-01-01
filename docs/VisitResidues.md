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
