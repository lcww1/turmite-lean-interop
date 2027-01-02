import Peak25.Waits
import GapBlank.Terminal
import Peak25.Sites
import Peak25.Opening

/-! Even within the second maximum interval the physical witness must
change. The four optional interior marks are unnecessary for this result. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] orbit

variable {T i : Nat} (c : ArrivalWithMarks T)

theorem persistent_mark (h : Peak i) : ∃ z ∈ common i, z ∈ marks := by
  have good : (tips.all fun u => points.any fun z =>
      decide (At u z ∧ z ∈ marks)) = true := by decide +kernel
  obtain ⟨z,p,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp good _ (found h).1)
  obtain ⟨a,b⟩ := of_decide_eq_true q
  exact ⟨z,List.mem_filter.mpr ⟨p,decide_eq_true a⟩,b⟩

include c

theorem at_each (h : Peak i) : ∃ z, Shared T i z ∧ AllFailed T i z := by
  obtain ⟨z,mem,m⟩ := persistent_mark h
  have hit := (possible c h z).mpr ⟨mem,(c.exterior.marked z m).2⟩
  exact ⟨z,(collapse c h z).1.mpr hit,(collapse c h z).2.mpr hit⟩

theorem changeover (lo : 5536 ≤ i) (hi : i < 5704) (z : Cell) :
    Shared T i z ↔ (AllFailed T i z) := by
  have h : Peak i := Or.inr (Or.inl ⟨lo,hi⟩)
  rw [(collapse c h z).1,(collapse c h z).2]

/-- The middle 68 starts allow both extremes and possibly a third site.
The first and last 50 starts each force a different singleton. -/
theorem middle (lo : 5536 ≤ i) (hi : i < 5704) (z : Cell) :
    Shared T i z ↔
      (z = (-538,-43) ∧ i < 5654) ∨ (z = (-539,-44) ∧ 5586 ≤ i) ∨
      (z = (-538,-44) ∧ 5586 ≤ i ∧ i < 5654 ∧ (orbit band.word T).symbols z ≠ 0) := by
  have h : Peak i := Or.inr (Or.inl ⟨lo,hi⟩)
  rw [(collapse c h z).1,possible c h z]
  have a := (c.exterior.marked (-538,-43) (by decide)).2
  have b := (c.exterior.marked (-539,-44) (by decide)).2
  by_cases early : i < 5586
  · have eq : common i = [(-538,-43)] := by
      unfold common
      rw [show tip i = (43,538) by unfold tip;repeat first | rfl | omega | split]
      decide
    simp [eq,show i < 5654 by omega,Nat.not_le.mpr early]
    rintro rfl
    exact a
  by_cases overlap : i < 5654
  · have eq : common i = [(-538,-43),(-538,-44),(-539,-44)] := by
      unfold common
      rw [show tip i = (44,538) by unfold tip;repeat first | rfl | omega | split]
      decide
    simp [eq,overlap,Nat.le_of_not_lt early]
    grind
  have eq : common i = [(-539,-44)] := by
    unfold common
    rw [show tip i = (44,539) by unfold tip;repeat first | rfl | omega | split]
    decide
  simp [eq,overlap,Nat.le_of_not_lt early]
  rintro rfl
  exact b

theorem no_fixed : ¬ ∃ z, ∀ j, Peak j → Shared T j z := by
  rintro ⟨z,h⟩
  have a := (middle c (i:=5536) (by decide) (by decide) z).mp
    (h 5536 (by unfold Peak;omega))
  have b := (middle c (i:=5654) (by decide) (by decide) z).mp
    (h 5654 (by unfold Peak;omega))
  simp at a b
  grind

end AtlasFrontier.LastFailure.Peak25
