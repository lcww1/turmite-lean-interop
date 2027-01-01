import Five
import Five.Prefix

/-! Optional exact visit histories. These use the original block inputs
again, with a different test on the departures. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem paint (t : Nat) :
    ((orbit band.word t).cell = (-72,59) ↔ t = 670879) ∧
    ((orbit band.word t).cell = (-71,59) ↔ t = 670878) ∧
    ((orbit band.word t).cell = (-112,14) ↔ t = 439984) := by
  by_cases h : t < 905365
  · exact of_decide_eq_true (before t (Nat.zero_le _) h)
  have away : ∀ z, axis.idle z → (orbit band.word t).cell ≠ z :=
    fun _ off e => solver.tail.never t (by omega) (e ▸ off)
  exact ⟨iff_of_false (away _ (by decide)) (by omega),
    iff_of_false (away _ (by decide)) (by omega),
    iff_of_false (away _ (by decide)) (by omega)⟩

end AtlasFrontier.Five
