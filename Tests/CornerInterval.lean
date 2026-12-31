module

public import TurmiteInterop.CornerInterval
public import Tests.DoubleLoss

/-! The southeast frontier on the first three moves of LLRLR.
A covered landing, then a second site, then one site replacing both. -/
@[expose] public section
namespace TurmiteInterop.Tests.CornerInterval
open Itinerary.Corner DoubleLoss
set_option autoImplicit false

theorem start : Boundary true false (Reached w 0) [(0,0)] := by
  have seen : Reached w 0 (0,0) := ⟨0,by decide,rfl⟩
  refine ⟨by simpa using seen,?_,?_⟩
  · simp
  · rintro z ⟨i,le,rfl⟩
    have : i = 0 := by omega
    subst i
    exact ⟨(0,0),List.mem_cons_self,by decide +kernel⟩

theorem covered : Boundary true false (Reached w 1) [(0,0)] := start.step

theorem entry : Boundary true false (Reached w 2) [(-1,-1),(0,0)] := covered.step

theorem replacement : Boundary true false (Reached w 3) [(0,-1)] := entry.step

/-- A site can be maximal at exactly one time, even on the full infinite walk. -/
theorem single (t : Nat) : Extreme true false (Reached w t) (-1,-1) ↔ t = 2 := by
  have a := (entry.exact_iff (z:=(-1,-1))).mpr (by decide)
  have b : ¬ Extreme true false (Reached w 1) (-1,-1) :=
    fun h => (by decide : (-1,-1) ∉ ([(0,0)] : List Cell)) (covered.exact_iff.mp h)
  have c : ¬ Extreme true false (Reached w 3) (-1,-1) :=
    fun h => (by decide : (-1,-1) ∉ ([(0,-1)] : List Cell)) (replacement.exact_iff.mp h)
  rw [a.lifetime_iff (b:=3) b a c t]
  omega

end TurmiteInterop.Tests.CornerInterval
