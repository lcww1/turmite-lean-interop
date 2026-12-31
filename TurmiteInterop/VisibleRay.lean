module

public import TurmiteInterop.CornerRay

/-! For a mixed word the blocker test needs only the present
support, the origin and the head. Individual hits can be erased. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner.Flank
set_option autoImplicit false

variable {sx sy : Bool} {c d a : Cell} {w : Word} {t : Nat}

/-- A blocker can be sought among visible sites. The outward quadrant
of a point on the ray can contain no reached site off the ray, since
that site would dominate the old extreme C. -/
theorem visible (g : Flank sx sy c d a) (e : Extreme sx sy (Reached w t) c)
    (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i) :
    (∃ y, OnRay sx sy c d a y ∧ Reached w t y) ↔
      ∃ y, OnRay sx sy c d a y ∧ Visible (walk w blank t) y := by
  constructor
  · rintro ⟨y,h,p⟩
    obtain ⟨b,n⟩ := (g.outside y (e.2 y p)).mpr h
    obtain ⟨x,v,over⟩ := ((beyond_closed sx sy y).history_iff mix t).mp
      ⟨y,p,Int.le_refl _,Int.le_refl _⟩
    refine ⟨x,(g.outside x (e.2 x (visible_reached v))).mp ⟨b.chain over,?_⟩,v⟩
    rintro rfl
    exact n (over.unique b)
  · rintro ⟨y,h,v⟩
    exact ⟨y,h,visible_reached v⟩

theorem visible_losses (g : Flank sx sy c d a) (e : Extreme sx sy (Reached w t) c)
    (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (seen : Reached w t a) (landing : pos w blank (t+1) = d) (z : Cell) :
    (Extreme sx sy (Reached w t) z ∧ ¬ Extreme sx sy (Reached w (t+1)) z) ↔
      z = c ∨ (z = a ∧ ∀ y, OnRay sx sy c d a y → ¬ Visible (walk w blank t) y) := by
  rw [g.losses e seen landing]
  have test := not_congr (g.visible e mix)
  simp only [not_exists,not_and] at test
  rw [test]

end TurmiteInterop.Itinerary.Corner.Flank
