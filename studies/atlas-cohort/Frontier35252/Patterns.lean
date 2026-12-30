import Frontier35252.Rotations
import Frontier35252.Profiles
import Frontier35252.Compare01

/-! Spatial periods of the displacement-class counts. The rotation is
within a single line, independently of the turn word's own period. -/
namespace AtlasFrontier.Short.Through35252
open TurmiteInterop TurmiteInterop.Itinerary Histogram
open Through876 (lineBlock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace Split

theorem support {z : Cell} (mem : z ∈ keys) :
    0 ≤ z.1 ∧ z.1 < 66 ∧ -130 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ -66 := by
  obtain ⟨i,hi,rfl⟩ := Table.in_range by_class mem
  simp only [fine] at *
  omega

def populations := profile keys 66 1
def shiftSize (s : Int) := if s < -118 then 6 else if s = -118 then 66 else 22

/-- Twelve diagonals of period six, one of period 66, then 52 of period 22. -/
theorem periods (s : Int) (lo : -130 ≤ s) (hi : s ≤ -66) :
    Least (populations s) (shiftSize s) := by
  have checked : (List.range 65).all (fun (i : Nat) =>
      let j := (i:Int)-130
      test (row fine 66 1 j) (shiftSize j)) = true := by decide +kernel
  rw [populations, profile_eq by_class, ← test_iff]
  have h := List.all_eq_true.mp checked (s+130).toNat (List.mem_range.mpr (by omega))
  simpa only [show ((s+130).toNat:Int)-130 = s by omega] using h

theorem counts : stats populations (-130) 65 = (3681,204,27) := by
  have eq : populations = row fine 66 1 := funext (profile_eq by_class 66 1)
  rw [eq]
  decide +kernel

theorem least_line :
    (lineBlock panel).count (-4356,0) = 18 ∧
    populations (-66) = List.flatten (List.replicate 3
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,1,1]) := by
  rw [Table.count_eq by_line,populations,profile_eq by_class]
  decide +kernel

end Split

namespace Preserved

theorem support {z : Cell} (mem : z ∈ keys) :
    0 ≤ z.1 ∧ z.1 < 26 ∧ -1562 ≤ 3*z.1 + z.2 ∧ 3*z.1 + z.2 ≤ -1448 := by
  obtain ⟨i,hi,rfl⟩ := Table.in_range by_class mem
  simp only [fine] at *
  omega

def populations := profile keys 26 3
def shiftSize (s : Int) := if s < -1556 then 1 else 26

/-- Six constant rows, then 109 of full spatial period 26. -/
theorem periods (s : Int) (lo : -1562 ≤ s) (hi : s ≤ -1448) :
    Least (populations s) (shiftSize s) := by
  have checked : (List.range 115).all (fun (i : Nat) =>
      let j := (i:Int)-1562
      test (row fine 26 3 j) (shiftSize j)) = true := by decide +kernel
  rw [populations, profile_eq by_class, ← test_iff]
  have h := List.all_eq_true.mp checked (s+1562).toNat (List.mem_range.mpr (by omega))
  simpa only [show ((s+1562).toNat:Int)-1562 = s by omega] using h

theorem counts : stats populations (-1562) 115 = (2620,17,13) := by
  have eq : populations = row fine 26 3 := funext (profile_eq by_class 26 3)
  rw [eq]
  decide +kernel

theorem least_line :
    (lineBlock panel).count (-37700,0) = 1 ∧
    populations (-1450) = List.replicate 25 0 ++ [1] := by
  rw [Table.count_eq by_line,populations,profile_eq by_class]
  decide +kernel

end Preserved
end AtlasFrontier.Short.Through35252
