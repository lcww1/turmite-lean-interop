module

public import TurmiteInterop.CornerHistory

/-! The mixed-word hypothesis cannot simply be dropped. -/
@[expose] public section
namespace TurmiteInterop.Tests.Corner
open Itinerary
set_option autoImplicit false

def southwest (z : Cell) := z.1 ≤ -1 ∧ z.2 ≤ -1

theorem closed : Itinerary.Corner.Closed false false southwest := by
  intro z hz y hx hy
  simp only [Itinerary.Corner.orient,southwest,Bool.false_eq_true,ite_false] at *
  omega

def circle : Word := ⟨[.left],by decide⟩

theorem no_mix :
    ¬ ∃ i, i < circle.turns.length ∧ letter circle 0 ≠ letter circle i := by
  rintro ⟨i,hi,h⟩
  change i < 1 at hi
  exact h (by rw [show i = 0 by omega])

theorem hidden :
    ¬ southwest (0,0) ∧ ¬ southwest (pos circle blank 4) ∧
    southwest (pos circle blank 2) ∧ ∀ z, ink circle blank 4 z = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold southwest
    decide +kernel
  · unfold southwest
    decide +kernel
  · unfold southwest
    decide +kernel
  · intro z
    have h := ink_rank (valid_blank circle) (X := pos circle blank) (t := 4) (fun _ _ => rfl) z
    rw [h]
    exact Nat.mod_one _

def mixed : Word := ⟨[.left,.left,.right],by decide⟩

example (T : Nat) (out : ¬ southwest (pos mixed blank T)) :
    (∃ t, t < T ∧ southwest (pos mixed blank t)) ↔
      ∃ z, southwest z ∧ ink mixed blank T z ≠ 0 :=
  closed.hit_iff ⟨2,by decide,by decide⟩ (by unfold southwest; decide) out

example (T : Nat) (z : Cell) (sx sy : Bool) :
    Itinerary.Corner.Extreme sx sy (Itinerary.Corner.Reached mixed T) z ↔
    Itinerary.Corner.Extreme sx sy (Itinerary.Corner.Visible (walk mixed blank T)) z :=
  Itinerary.Corner.extreme_iff ⟨2,by decide,by decide⟩ T sx sy z

end TurmiteInterop.Tests.Corner
