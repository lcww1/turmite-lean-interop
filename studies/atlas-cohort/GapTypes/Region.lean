import LastFailure.Inventory

/-! A forward region separating the departures from the conflicts gives a
linear check in the sizes of the two input lists. The region may be convex
without being closed under taking axis-aligned bounding boxes. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

/-- No departure ray can contain a conflict when a forward-invariant
predicate separates the two lists. -/
theorem separated {R : Cell → Prop} [DecidablePred R] {d : Cell}
    {B : Panel} {xs D : List Cell} (hd : d ≠ (0,0))
    (fwd : ∀ z k, R z → R (shift d k z))
    (good : (xs.all fun z => decide (B.Inside z ∧ R z)) = true)
    (bad : (D.all fun z => decide (¬ R z)) = true) :
    (xs.all fun x => decide (B.Inside x ∧ height D (single x) d = 0)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.all_eq_true.mp good x hx
  obtain ⟨box,inside⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨box,Nat.eq_zero_of_not_pos ?_⟩
  intro wrong
  obtain ⟨z,m,k,_,hit⟩ := (height_spec hd D 0).mp wrong
  have eq : back d k z = x := by
    simp only [single,Panel.Inside] at hit
    apply Prod.ext <;> omega
  have e := fwd _ k (eq.symm ▸ inside : R (back d k z))
  rw [shift_back] at e
  exact of_decide_eq_true (List.all_eq_true.mp bad z m) e

end AtlasFrontier.LastFailure
