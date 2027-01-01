module

public import TurmiteInterop.CornerRow

/-! Moving a northwest extreme one unit west can remove one or two
sites. A wider gap between rows allows a third outcome. -/
@[expose] public section
namespace TurmiteInterop.Tests.CornerRow
open Itinerary.Corner
set_option autoImplicit false

def old (p : Cell) := p = (2,1) ∨ p = (0,0)
def added (x : Int) (p : Cell) := old p ∨ p = (x,1)

theorem advance (x : Int) (lo : 0 ≤ x) (hi : x ≤ 2) (p : Cell) :
    Extreme false true (added x) p ↔ p = (x,1) ∨ p = (0,0) ∧ 0 < x := by
  have a : Extreme false true old (2,1) := by
    refine ⟨Or.inl rfl,?_⟩
    rintro _ (rfl | rfl) h
    · rfl
    · exact (False.elim ((by decide : ¬ Beyond false true (2,1) (0,0)) h))
  have b : Extreme false true old (0,0) := by
    refine ⟨Or.inr rfl,?_⟩
    rintro _ (rfl | rfl) h
    · exact (False.elim ((by decide : ¬ Beyond false true (0,0) (2,1)) h))
    · rfl
  have h := Extreme.row_iff (m := (x,1)) (z := p) (Q := added x)
    a b (by decide) lo hi rfl (fun _ h => Or.inl h) (Or.inr rfl)
    (by
      rintro _ (h | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Int.le_refl _,Int.le_refl _⟩))
  have apart : ((2,1) : Cell) ≠ (0,0) := by decide
  rw [h]
  simp only [orient]
  have oldSites (hz : Extreme false true old p) : p = (2,1) ∨ p = (0,0) := hz.1
  grind

theorem single (p : Cell) :
    Extreme false true (added 1) p ↔ p = (1,1) ∨ p = (0,0) := by
  simpa using advance 1 (by decide) (by decide) p

theorem double (p : Cell) : Extreme false true (added 0) p ↔ p = (0,1) := by
  simpa using advance 0 (by decide) (by decide) p

/-- With a two-row gap the middle site can be extreme as well. -/
theorem middle :
    Extreme false true (fun p => p = (2,2) ∨ p = (0,0) ∨ p = (1,1)) (1,1) := by
  refine ⟨Or.inr (Or.inr rfl),?_⟩
  rintro _ (rfl|rfl|rfl) h <;> simp [Beyond,orient] at *

end TurmiteInterop.Tests.CornerRow
