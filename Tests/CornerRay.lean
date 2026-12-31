module

public import TurmiteInterop.VisibleRay
public import Tests.DoubleLoss

/-! An actual pair on the third move of LLRLR and a set with a gap.
The second test is purely geometric. See Sweep40.Gap5886 for a walk. -/
@[expose] public section
namespace TurmiteInterop.Tests.CornerRay
open Itinerary.Corner DoubleLoss
set_option autoImplicit false

theorem pair (z : Cell) :
    (Extreme true false (Reached w 2) z ∧ ¬ Extreme true false (Reached w 3) z) ↔
      z = (-1,-1) ∨ z = (0,0) := by
  have shape : Flank true false (-1,-1) (0,-1) (0,0) := by decide
  have both := early.1
  have free := (shape.clear both.2.1 both.1.1).mp both.1
  rw [shape.losses both.2.1 both.1.1 (by decide +kernel) z]
  exact or_congr Iff.rfl ⟨And.left,fun eq => ⟨eq,free⟩⟩

def seen (z : Cell) : Prop := z = (0,0) ∨ z = (1,1) ∨ z = (1,4)

theorem gap : ¬ seen (1,2) ∧ ¬ seen (1,3) ∧ ¬ Extreme false true seen (1,1) := by
  have shape : Flank false true (0,0) (0,1) (1,1) := by decide
  have e : Extreme false true seen (0,0) := by
    refine ⟨Or.inl rfl,?_⟩
    rintro _ (rfl|rfl|rfl) <;> decide
  have a : seen (1,1) := Or.inr (Or.inl rfl)
  exact ⟨by unfold seen; decide,by unfold seen; decide,fun h =>
    (shape.clear e a).mp h (1,4) (by decide) (Or.inr (Or.inr rfl))⟩

end TurmiteInterop.Tests.CornerRay
