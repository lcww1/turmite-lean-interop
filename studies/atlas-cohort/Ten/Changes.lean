import Ten.Summary

/-! Two mechanisms for a missing common cell, and a recurrent witness
whose copy index counts down to the unique peak. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def digits (c : Cell) (m : Nat) :=
  (pairs c m).map fun (j,z) => (j,z,ink z,ink (next m z))

/-- For the shortest interrupted lag the two changes are consecutive
comparisons on one ray. Both are absent at multiplier three. -/
theorem two_changes {i : Nat} (h : window 1 i) :
    digits (box i) 2 = [(0,(104,-83),0,1),(1,(108,-79),1,0)] ∧
    digits (box i) 3 = [(0,(104,-81),3,0),(0,(105,-81),3,0),(0,(106,-81),2,0)] ∧
    ink (104,-83) = 0 ∧ ink (next 3 (104,-83)) = 0 ∧
    (∀ j : Nat, ¬(104 + (j:Int)*6 ≤ 108 ∧ -79 ≤ -81 + (j:Int)*6)) := by
  rw [same_window h]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j
  omega

theorem later_two {i : Nat} :
    (window 2 i → digits (box i) 2 = [(0,(106,-81),2,0)]) ∧
    (window 3 i → digits (box i) 2 = [(0,(108,-79),1,0)]) := by
  constructor <;> intro h <;> rw [same_window h] <;> decide +kernel

theorem peak_groups {i : Nat} (h : window 15 i) :
    live i = peak ∧ 78*(live i).length = 780 ∧
    78*(measure (box i) (live i)).sizes.sum = 9126 := by
  unfold window at h
  have e := (maximum i).2.2 (by omega) (by omega)
  rw [e,same_window (k:=15) h]
  decide +kernel

/-- Exactly the three interruptions of multiplier five. -/
theorem fifth {i : Nat} :
    5 ∈ live i ↔ window 5 i ∨ window 10 i ∨ window 15 i := by
  rw [listed]
  change _ ∧ TurmiteInterop.Interruptions.contains
    [(954,1032),(1814,1892),(2674,2752)] i = true ↔ _
  simp [TurmiteInterop.Interruptions.contains,window]

theorem countdown {i : Nat} :
    (window 5 i → digits (box i) 5 = [(1,(122,-59),0,1),(2,(132,-49),1,0)]) ∧
    (window 10 i → digits (box i) 5 = [(0,(122,-59),0,1),(1,(132,-49),1,0)]) ∧
    (window 15 i → digits (box i) 5 = [(0,(132,-49),1,0)]) := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> rw [same_window h] <;> decide +kernel

theorem shared_windows {i : Nat} :
    (window 1 i → shared (box i) (live i) = []) ∧
    (window 2 i → shared (box i) (live i) = [(106,-81)]) ∧
    (window 3 i → shared (box i) (live i) = [(108,-79)]) ∧
    (window 5 i → shared (box i) (live i) = []) ∧
    (window 10 i → shared (box i) (live i) = [(132,-49)]) ∧
    (window 15 i → shared (box i) (live i) = [(132,-49)]) := by
  have mid : ∀ k ∈ [5,10], ∀ t, window k t → live t = live (172*k+94) := by
    have all : ([5,10].all fun k => (List.range' (172*k+94) 78).all fun t =>
        decide (live t = live (172*k+94))) = true := by decide +kernel
    intro k hk t h
    unfold window at h
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k hk) t
      (List.mem_range'.mpr ⟨t-(172*k+94),by omega,by omega⟩))
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> rw [same_window h]
  · rw [first_three (by decide) h];decide +kernel
  · rw [first_three (by decide) h];decide +kernel
  · rw [first_three (by decide) h];decide +kernel
  · rw [mid 5 (by decide) i h];decide +kernel
  · rw [mid 10 (by decide) i h];decide +kernel
  · rw [(peak_groups h).1];decide +kernel

end AtlasFrontier.Ten
