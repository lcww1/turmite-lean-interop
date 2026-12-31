module

public import TurmiteInterop.CornerLoss

/-! A new extreme may replace two old extremes in a single step. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

variable {w : Word} {sx sy : Bool} {t : Nat} {z : Cell}

/-- The landing that displaces an old extreme is a first arrival, and
is itself extreme in that order. -/
theorem Extreme.replacement (e : Extreme sx sy (Reached w t) z)
    (loss : ¬ Extreme sx sy (Reached w (t+1)) z) :
    ¬ Reached w t (pos w blank (t+1)) ∧
    Extreme sx sy (Reached w (t+1)) (pos w blank (t+1)) := by
  obtain ⟨over,ne⟩ := e.loss_iff.mp loss
  refine ⟨fun hit => ne (e.2 _ hit over),⟨_,Nat.le_refl _,rfl⟩,?_⟩
  rintro y ⟨i,hi,h⟩ d
  by_cases prior : i ≤ t
  · have same := e.2 _ ⟨i,prior,h⟩ (over.chain d)
    subst y
    rw [same] at d
    exact False.elim (ne (over.unique d).symm)
  have : i = t+1 := by omega
  rw [this] at h
  exact h.symm

/-- Given a loss from elsewhere, the only possible additional loss
is at the current head. Its turn determines whether both disappear. -/
theorem Extreme.all_losses (e : Extreme sx sy (Reached w t) z)
    (off : pos w blank t ≠ z) (loss : ¬ Extreme sx sy (Reached w (t+1)) z)
    (later : 0 < t) (y : Cell) :
    (Extreme sx sy (Reached w t) y ∧ ¬ Extreme sx sy (Reached w (t+1)) y) ↔
    y = z ∨ (y = pos w blank t ∧ Extreme sx sy (Reached w t) y ∧
      letter w (old w blank t) ≠ forcedTurn sx sy y) := by
  constructor
  · rintro ⟨ey,ly⟩
    by_cases here : pos w blank t = y
    · exact Or.inr ⟨here.symm,ey,(ey.here_iff later here).mp ly⟩
    exact Or.inl (e.unique_remote ey off here loss ly)
  · rintro (rfl|⟨here,ey,turn⟩)
    · exact ⟨e,loss⟩
    · exact ⟨ey,(ey.here_iff later here.symm).mpr turn⟩

end TurmiteInterop.Itinerary.Corner
