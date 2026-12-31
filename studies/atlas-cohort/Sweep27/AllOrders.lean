import Sweep27.Distant
import TurmiteInterop.CornerOrders

/-! The two southeast losses exhaust all four directions together. -/
namespace AtlasFrontier.SwitchGuard.Distant
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
attribute [local irreducible] walk

theorem all_orders (sx sy : Bool) (z : Cell) :
    (Extreme sx sy (Reached word 14019718) z ∧ ¬ Extreme sx sy (Reached word 14019719) z) ↔
    sx = true ∧ sy = false ∧ (z = (354,329) ∨ z = (353,-355)) := by
  constructor
  · rintro ⟨e,loss⟩
    have off : pos word blank 14019718 ≠ (354,329) := by rw [three.2.2.1]; decide
    obtain ⟨rfl,rfl⟩ := three.1.1.only_order off three.1.2 e loss
    exact ⟨rfl,rfl,(pair z).mp ⟨e,loss⟩⟩
  · rintro ⟨rfl,rfl,h⟩
    exact (pair z).mpr h

/-- The entire four-frontier update. Only the southeast changes. -/
theorem update (sx sy : Bool) (z : Cell) :
    Extreme sx sy (Reached word 14019719) z ↔
    if sx = true ∧ sy = false then
      z = (354,-355) ∨
        (Extreme sx sy (Reached word 14019718) z ∧ z ≠ (354,329) ∧ z ≠ (353,-355))
    else Extreme sx sy (Reached word 14019718) z := by
  split
  next h =>
      obtain ⟨rfl,rfl⟩ := h
      constructor
      · intro e
        rcases e.old_or_new (t:=14019718) with ⟨h,_⟩|old
        · exact Or.inl (h.trans three.2.2.2.1)
        · exact Or.inr ⟨old,fun eq => ((pair z).mpr (Or.inl eq)).2 e,
            fun eq => ((pair z).mpr (Or.inr eq)).2 e⟩
      · rintro (rfl|⟨old,a,b⟩)
        · exact fresh.2
        · exact Classical.byContradiction fun lost => ((pair z).mp ⟨old,lost⟩).elim a b
  next h =>
      have off : pos word blank 14019718 ≠ (354,329) := by rw [three.2.2.1]; decide
      exact three.1.1.unchanged off three.1.2 h z

end AtlasFrontier.SwitchGuard.Distant
