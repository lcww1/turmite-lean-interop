module

public import TurmiteInterop.DoubleLoss

/-! Test for a second displaced site on a unit square. The single
site next to the square need not reveal the history of the ray. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- In the northwest example C = (0,0), D = (0,1), A = (1,1).
D is one step farther out than C and A on their respective axes. -/
def Flank (sx sy : Bool) (c d a : Cell) : Prop :=
  (c.1 = d.1 ∧ a.2 = d.2 ∧ orient sy c.2 = orient sy d.2 + 1 ∧
    orient sx a.1 = orient sx d.1 + 1) ∨
  (c.2 = d.2 ∧ a.1 = d.1 ∧ orient sx c.1 = orient sx d.1 + 1 ∧
    orient sy a.2 = orient sy d.2 + 1)

instance (sx sy : Bool) (c d a : Cell) : Decidable (Flank sx sy c d a) := by
  unfold Flank
  infer_instance

/-- Start at A, travel parallel to the step from C to D and exclude A. -/
def OnRay (sx sy : Bool) (c d a y : Cell) : Prop :=
  if c.1 = d.1 then y.1 = a.1 ∧ orient sy y.2 < orient sy a.2
  else y.2 = a.2 ∧ orient sx y.1 < orient sx a.1

instance (sx sy : Bool) (c d a y : Cell) : Decidable (OnRay sx sy c d a y) := by
  unfold OnRay
  split <;> infer_instance

namespace Flank

variable {sx sy : Bool} {c d a : Cell} {w : Word} {t : Nat}

theorem corners (g : Flank sx sy c d a) :
    c ≠ a ∧ Beyond sx sy c d ∧ d ≠ c ∧ Beyond sx sy a d ∧ d ≠ a := by
  cases sx <;> cases sy <;> simp [Flank,Beyond,orient,Prod.ext_iff] at * <;> omega

theorem outside (g : Flank sx sy c d a) (y : Cell) (old : Beyond sx sy c y → y = c) :
    Beyond sx sy a y ∧ y ≠ a ↔ OnRay sx sy c d a y := by
  cases sx <;> cases sy <;> simp [Flank,Beyond,orient,OnRay,Prod.ext_iff] at * <;>
    split <;> omega

private theorem shadow (g : Flank sx sy c d a) (z : Cell)
    (old : Beyond sx sy z c → c = z) (lost : Beyond sx sy z d ∧ d ≠ z) :
    z = c ∨ Beyond sx sy z a := by
  cases sx <;> cases sy <;> simp [Flank,Beyond,orient,Prod.ext_iff] at * <;> omega

theorem clear {P : Cell → Prop} (g : Flank sx sy c d a) (e : Extreme sx sy P c)
    (seen : P a) :
    Extreme sx sy P a ↔ ∀ y, OnRay sx sy c d a y → ¬ P y := by
  constructor
  · intro f y h p
    have b := (g.outside y (e.2 y p)).mpr h
    exact b.2 (f.2 y p b.1)
  · intro free
    refine ⟨seen,?_⟩
    intro y p b
    exact Classical.byContradiction fun ne =>
      free y ((g.outside y (e.2 y p)).mp ⟨b,ne⟩) p

/-- All losses in the specified order. Neither a mixed rule nor a
positive clock is required. The two previously reached sites are
given, with only C assumed extreme. -/
theorem losses (g : Flank sx sy c d a) (e : Extreme sx sy (Reached w t) c)
    (seen : Reached w t a) (landing : pos w blank (t+1) = d) (z : Cell) :
    (Extreme sx sy (Reached w t) z ∧ ¬ Extreme sx sy (Reached w (t+1)) z) ↔
      z = c ∨ (z = a ∧ ∀ y, OnRay sx sy c d a y → ¬ Reached w t y) := by
  obtain ⟨_,b1,n1,b2,n2⟩ := g.corners
  constructor
  · rintro ⟨f,h⟩
    have lost := f.loss_iff.mp h
    rw [landing] at lost
    rcases g.shadow z (f.2 c e.1) lost with same | over
    · exact .inl same
    · have eq := f.2 a seen over
      subst z
      exact .inr ⟨rfl,(g.clear e seen).mp f⟩
  · rintro (rfl | ⟨rfl,v⟩)
    · exact ⟨e,e.loss_iff.mpr (by rw [landing]; exact ⟨b1,n1⟩)⟩
    · have f := (g.clear e seen).mpr v
      exact ⟨f,f.loss_iff.mpr (by rw [landing]; exact ⟨b2,n2⟩)⟩

end Flank
end TurmiteInterop.Itinerary.Corner
