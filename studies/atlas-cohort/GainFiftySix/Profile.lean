import GainFortyEight.Fixed
import GainFiftySix.Shared

/-! All fourteen western columns eventually need a separate representative.
The list is in temporal order of the last record in each column. -/
namespace AtlasFrontier.GainFiftySix.LLRRLLR
open TurmiteInterop GainForty.Records
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

theorem profile_check : check (-169) 14 ledger = true := by decide +kernel

def final : List Cell :=
  [(-175,54),(-176,53),(-180,43),(-177,52),(-178,51),(-179,50),(-181,40),
   (-170,89),(-174,77),(-169,90),(-171,88),(-172,87),(-173,84),(-182,37)]

theorem final_eq {n : Nat} (late : 58338087 < n) : profile ledger n = final := by
  have bound : ledger.all (fun e => decide (e.1 ≤ 58338087)) = true := by decide +kernel
  have same : points ledger n = points ledger 58720256 := by
    apply points_congr
    intro e mem
    have := of_decide_eq_true (List.all_eq_true.mp bound e mem)
    omega
  rw [profile,same]
  decide +kernel

theorem fourteen_iff (n : Nat) : (profile ledger n).length = 14 ↔ 58338087 < n := by
  have checked : (anchors ledger).all (fun m =>
      decide ((profile ledger m).length = 14) == decide (58338087 < m)) = true := by decide +kernel
  obtain ⟨m,mem,_,same⟩ := earlier ledger n
  have good := List.all_eq_true.mp checked m mem
  simp only [beq_iff_eq,decide_eq_decide] at good
  rw [profile,points_congr same,← profile,good]
  exact (same (58338087,(-182,37)) (by decide +kernel)).symm

/-- Exact best y for each of the fourteen western x cutoffs, in increasing x order. -/
def heights : List Int := [37,40,43,50,51,52,53,54,77,84,87,88,89,90]

theorem columns (i : Nat) (lt : i < 14) :
    let z : Cell := ((i:Int)-182,heights[i]'(by exact lt))
    z ∈ final ∧ ∀ y : Int, Answer final (z.1,y) ↔ y ≤ z.2 := by
  have test : ((List.range 14).all fun j =>
      decide (((j:Int)-182, heights[j]?.getD 0) ∈ final) &&
      (final.all fun a => decide (a.1 ≤ (j:Int)-182 → a.2 ≤ heights[j]?.getD 0))) =
      true := by decide +kernel
  have ok := List.all_eq_true.mp test i (List.mem_range.mpr lt)
  have valid : i < heights.length := lt
  simp only [List.getElem?_eq_getElem valid,Option.getD_some,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,fun y => ⟨?_,fun h => ⟨_,ok.1,Int.le_refl _,h⟩⟩⟩
  rintro ⟨a,mem,left,up⟩
  exact Int.le_trans up (ok.2 a mem left)

end AtlasFrontier.GainFiftySix.LLRRLLR
