import Sweep56.Row

/-! An entry and a loss are changes of a site in a particular order.
This checks all four orders, including the 62 moves without a change. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
attribute [local irreducible] walk

private theorem separate (start : Start) (tr : Exact) (i : Nat) (hi : i ≤ 77) :
    ¬ fixed (tip i) := by
  rintro ⟨e,d,_⟩
  exact d (start.1.2 _ e.1 ⟨(bounds tr i hi).2.1,Int.le_refl _⟩)

theorem changes (start : Start) (tr : Exact) (i : Nat) (hi : i < 77)
    (sx sy : Bool) (z : Cell) :
    ((Extreme sx sy (seen i) z ∧ ¬ Extreme sx sy (seen (i+1)) z) ↔
      sx = false ∧ sy = true ∧ i+1 ∈ times ∧ (z = tip i ∨ i+1 = 77 ∧ z = lowerSite)) ∧
    ((¬ Extreme sx sy (seen i) z ∧ Extreme sx sy (seen (i+1)) z) ↔
      sx = false ∧ sy = true ∧ i+1 ∈ times ∧ z = tip (i+1)) := by
  by_cases side : sx = false ∧ sy = true
  · obtain ⟨rfl,rfl⟩ := side
    rw [front start tr i (by omega),front start tr (i+1) hi]
    have one := separate start tr i (by omega)
    have two := separate start tr (i+1) hi
    have dif (k : Nat) : tip k ≠ lowerSite := by simp [tip,lowerSite]
    have b : ¬ fixed lowerSite := fun e => e.2.2 rfl
    obtain ⟨_,_,_,_,_,_,_,test⟩ := step_spec tr i hi
    split at test
    next hit =>
      have change : tip (i+1) ≠ tip i := by
        intro eq
        have eq' : col (i+1) = col i := congrArg Prod.fst eq
        have := test.1
        omega
      have di := dif i
      have := dif (i+1)
      grind
    next missed =>
      have same : tip (i+1) = tip i := by rw [tip,test]; rfl
      have last : i+1 ≠ 77 := fun eq => missed (eq.symm ▸ (show 77 ∈ times by decide))
      grind
  · rw [other start tr i (by omega) sx sy side,other start tr (i+1) hi sx sy side]
    grind

/-- Exactly fifteen change clocks. The last one also removes the site in the lower row. -/
theorem change_iff (start : Start) (tr : Exact) (i : Nat) (hi : i < 77) :
    (∃ sx sy z, ¬ (Extreme sx sy (seen i) z ↔ Extreme sx sy (seen (i+1)) z)) ↔
    i+1 ∈ times := by
  constructor
  · rintro ⟨a,b,z,h⟩
    obtain ⟨loss,gain⟩ := changes start tr i hi a b z
    grind
  · intro h
    obtain ⟨yes,no⟩ := (changes start tr i hi false true (tip i)).1.mpr
      ⟨rfl,rfl,h,Or.inl rfl⟩
    exact ⟨_,_,_,fun eq => no (eq.mp yes)⟩

end AtlasFrontier.SwitchGuard.Row56
