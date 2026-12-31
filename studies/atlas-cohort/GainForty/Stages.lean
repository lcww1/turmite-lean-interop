import GainForty.Guard
import GainForty.Growth
import GainForty.Complete

/-! Separate the memory required by replay from the three thresholds
for relaxing the western guard. All tests concern departures. -/
namespace AtlasFrontier.GainForty
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainEight (Thresholds budget)
set_option autoImplicit false
attribute [local irreducible] walk

def Stages (j n : Nat) :=
  (41914193 < n → 1 ≤ j) ∧ (42023453 < n → 2 ≤ j) ∧ (42054927 < n → 3 ≤ j)

theorem permission_iff {j n : Nat} (le : n ≤ 42074112) :
    (∀ i, i < n → permitted j (path i) = true) ↔ Stages j n := by
  constructor
  · intro ok
    have allowed {i : Nat} {z : Cell} (eq : path i = z) (hi : i < n) :
        permitted j z = true := eq ▸ ok i hi
    refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
    · have h := allowed positions.1 t
      simp only [permitted,decide_eq_true_eq] at h
      omega
    · have h := allowed positions.2.1 t
      simp only [permitted,decide_eq_true_eq] at h
      omega
    have h := allowed positions.2.2 t
    simp only [permitted,decide_eq_true_eq] at h
    omega
  rintro ⟨a,b,c⟩ i lt
  simp only [permitted,decide_eq_true_eq]
  by_cases left : (path i).1 ≤ -169
  · have h := coverage.covers i (by omega) left
    simp [Records.Reported,ledger] at h
    omega
  exact Or.inl (by omega)

/-- Necessary and sufficient conditions for the executable checker.
The same criterion applies when checking the entire prefix in one
frame or using the cumulative final margins of the expanding frame. -/
theorem guarded_growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 42074112) (k j : Nat) :
    (∃ b, GuardedReplay.loop (permitted j) { p.target with bits := k } (ant band) n
      (MovingReplay.Cursor.start initial) = some b) ↔
    Needs p n ∧ Thresholds k n ∧ Stages j n := by
  rw [Guard.success_iff,SparseReplay.start]
  exact and_congr (growth original le) (and_congr (budget k n) (permission_iff le))

end AtlasFrontier.GainForty
