import Ten.Totals

/-! Explicit copy bound on interrupted tests, and a fixed value pair
at every lag and start in the peak. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem depth_check :
    (census.all fun s => s.ms.all fun m =>
      (List.range' 3 (17/m+1-3)).all fun j => (hits (box s.lo) m j).isEmpty) = true := by
  decide +kernel

theorem depth {i m j : Nat} {z : Cell} (mem : m ∈ live i) (hit : (j,z) ∈ pairs (box i) m) :
    j ≤ 2 := by
  have limit : i < 3096 := by
    by_cases hi : i < 3096
    · exact hi
    rw [ended (by omega)] at mem
    contradiction
  obtain ⟨s,h,t,e,_⟩ := locate limit
  have ok := List.all_eq_true.mp verified_census _ h
  simp only [Slice.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  rw [(ok.1 i t).1] at hit
  rw [e] at mem
  by_cases small : j ≤ 2
  · exact small
  obtain ⟨k,hk,mk⟩ := List.mem_flatMap.mp hit
  obtain ⟨q,inside,eq⟩ := List.mem_map.mp mk
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have bound := List.mem_range.mp hk
  have late : k ∈ List.range' 3 (17/m+1-3) :=
    List.mem_range'.mpr ⟨k-3,by omega,by omega⟩
  have clear := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    depth_check s h) m mem) k late
  simp only [List.isEmpty_iff] at clear
  rw [clear] at inside
  contradiction

theorem peak_read {i m : Nat} (h : window 15 i) (hm : m ∈ live i) :
    (0,(132,-49)) ∈ pairs (box i) m ∧ ink (132,-49) = 1 ∧ ink (next m (132,-49)) = 0 := by
  rw [(peak_groups h).1] at hm
  rw [same_window h]
  have all : (peak.all fun n => decide
    ((0,(132,-49)) ∈ pairs (102+15*2,-87+15*2) n ∧ ink (132,-49) = 1 ∧
       ink (next n (132,-49)) = 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ hm)

end AtlasFrontier.Ten
