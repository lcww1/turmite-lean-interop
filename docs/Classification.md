# Reusing the fixed-path classification

Atlas study paths refer to `studies/atlas-cohort` in the separate `turmite-atlas-proofs` project.

The library works for every nonempty cyclic L/R word on the square lattice. The starting phase at each site must be valid. Infinite initial paint is allowed. The reference trajectory must already be known to translate with nonzero drift.

This API is included in v0.2.0. The earlier v0.1.0 tag still supplies the six original bridge results. For local reuse, require the checkout by path in a Lean 4.37.1 project and run `lake update TurmiteLeanInterop`.

```toml
[[require]]
name = "TurmiteLeanInterop"
path = "../turmite-lean-interop"
```

## Start from an existing positional result

```lean
import TurmiteInterop.RotationTest
open TurmiteInterop TurmiteInterop.Itinerary

-- A single recolouring with no observed highway certifies flexibility.
-- Then any positive multiple of the least positional lag is attainable.
example {w : Word} {s r : State} {n : Nat}
    (len : w.turns.length = n+1) (ok : Valid w s) (hw : Highway w s)
    (valid : Valid w r) (same : Follows w s r)
    (none : ¬ Steady.Highway (machine w n) (encode r n)) :
    ∃ p, LeastLag (PosPeriod w s) p ∧ ∀ m, 0 < m →
      ∃ t, Valid w t ∧ Follows w s t ∧
        LeastLag (ObsPeriod (machine w n) (encode t n)) (p*m) := by
  obtain ⟨p,least,rigid | flexible⟩ := Itinerary.classify len ok hw
  · obtain ⟨_,_,_,uniform⟩ := rigid
    obtain ⟨hp,u,hu,A,obs⟩ := (uniform r valid same).2.1
    exact absurd ⟨A,p,u,hp,hu,obs⟩ none
  · exact ⟨p,least,flexible.1⟩
```

`Follows w s r` fixes the initial heading and every head position, including time zero. For a valid proposed tape with that pose, [`follows_iff`](../TurmiteInterop/Itinerary.lean) reduces the trajectory equality to independent conditions at the individual sites. The time of a read is the number of completed moves.

## Use an explicit path or period

1. Construct a [`Plan w s`](../TurmiteInterop/VisitTransport.lean) with the displacement `v`, least positive positional lag `p`, positional cut `N`, validity and their proofs. Alternatively use `obtain ⟨h⟩ := plan_exists ok hw`.
2. For an arbitrary compatible tape, [`h.spectrum`](../TurmiteInterop/PathSpectrum.lean) characterises each positive observed lag and vector. `h.InitialPeriod r d` compares the **initial** phases at reference positions separated by `h.p*d`. `h.lag_iff` drops the displacement. Neither theorem needs a chosen cut.
3. Use `h.clear_bound` for the explicit cut `K = h.N + (h.N+h.p+1)*h.p`, or supply any earlier cut with a proof of `h.Clear K`. This means K exceeds the positional onset and every departure from K onward avoids all sites occupied through `h.N+h.p`. The [prefix bound](../TurmiteInterop/Geometry.lean) uses the unit step size and nonzero drift.
4. [`h.fits_window`](../TurmiteInterop/PhaseChoices.lean) bounds the compatibility check at time t by a finite interval ending at `t + horizon h.p h.v`. `h.Flexible K` means some site in the next block accepts two distinct initial phases. [`h.dichotomy`](../TurmiteInterop/Classification.lean) proves both outcomes. `h.flexible_iff` makes the test independent of which cleared block was chosen.
5. For constructive input to the proof, `h.realize` accepts a sequence of admissible phases on one translated ray. `h.encode_bits` handles a predicate on the naturals. The resulting tapes may be noncomputable. `h.single_edit` separately controls finite recolourings of a finitely painted reference.

## Test a blank-background block

Use the [visit-count theorem](VisitCount.md) to obtain the minimum from one certified positional block. The Atlas census illustrates both outcomes.

If the block sites start at zero and the least total visit count is m, evaluate `rotationTest w m`. A true result means that a positive phase offset below the word length gives the same first m turns. This includes offsets that preserve the entire word. [`Plan.rotation_iff`](../TurmiteInterop/RotationTest.lean) proves the equivalence from visit-rank witnesses. The block may contain multiple visits to one site, and the total includes visits outside the block. A short local segment by itself cannot establish the input hypotheses.

See the [LLR application](../studies/primitive-highways/Primitive.lean) for a proof of the input witnesses, the opposite binary case, and an independent derivation of all least multiples. The [research note](../studies/primitive-highways/Note.md) explains the geometric argument and [traces the method](../studies/primitive-highways/Note.md#5-relation-to-prior-work) from Jillhewar and Ke to McNamara’s multicolour treatment.
