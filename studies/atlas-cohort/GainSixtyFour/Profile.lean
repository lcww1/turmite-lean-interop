import GainFortyEight.Fixed
import GainSixtyFour.Shared

/-! The maximum single-prefix size is transient. The last record
occurs after a larger profile has already been displaced. -/
namespace AtlasFrontier.GainSixtyFour.LLRRLLR
open TurmiteInterop GainForty.Records
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

theorem profile_check : check (-169) 15 ledger = true := by decide +kernel

def final : List Cell :=
  [(-170,89),(-169,90),(-171,88),(-172,87),(-173,84),(-175,78),(-176,71),(-177,58),(-178,57),(-182,55),(-181,56),(-184,53),(-183,54)]

theorem final_eq {n : Nat} (late : 64561057 < n) : profile ledger n = final := by
  have bound : ledger.all (fun e => decide (e.1 ≤ 64561057)) = true := by decide +kernel
  have same : points ledger n = points ledger 67108864 := by
    apply points_congr
    intro e mem
    have := of_decide_eq_true (List.all_eq_true.mp bound e mem)
    omega
  rw [profile,same]
  decide +kernel

theorem fifteen_iff (n : Nat) :
    (profile ledger n).length = 15 ↔ 64517815 < n ∧ n ≤ 64560868 := by
  have checked : (anchors ledger).all (fun m =>
      decide ((profile ledger m).length = 15) ==
        decide (64517815 < m ∧ m ≤ 64560868)) = true := by decide +kernel
  obtain ⟨m,mem,_,same⟩ := earlier ledger n
  have good := List.all_eq_true.mp checked m mem
  simp only [beq_iff_eq,decide_eq_decide] at good
  rw [profile,points_congr same,← profile,good]
  have a : 64517815 < n ↔ 64517815 < m := same (64517815,(-184,35)) (by decide +kernel)
  have b : 64560868 < n ↔ 64560868 < m := same (64560868,(-182,52)) (by decide +kernel)
  omega

/-- Exact best y for each of the sixteen western x cutoffs, in increasing x order. -/
def heights : List Int := [53,54,55,56,56,56,57,58,71,78,78,84,87,88,89,90]

theorem columns (i : Nat) (lt : i < 16) :
    let z : Cell := ((i:Int)-184,heights[i]'(by exact lt))
    ∀ y : Int, Answer final (z.1,y) ↔ y ≤ z.2 := by
  have test : ((List.range 16).all fun j =>
      (final.any fun a => decide (a.1 ≤ (j:Int)-184 ∧ heights[j]?.getD 0 ≤ a.2)) &&
      (final.all fun a => decide (a.1 ≤ (j:Int)-184 → a.2 ≤ heights[j]?.getD 0))) =
      true := by decide +kernel
  have ok := List.all_eq_true.mp test i (List.mem_range.mpr lt)
  have valid : i < heights.length := lt
  simp only [List.getElem?_eq_getElem valid,Option.getD_some,Bool.and_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨b,hb,left,up⟩ := ok.1
  intro z y
  refine ⟨?_,fun h => ⟨b,hb,left,Int.le_trans h up⟩⟩
  rintro ⟨a,mem,left,up⟩
  exact Int.le_trans up (ok.2 a mem left)

end AtlasFrontier.GainSixtyFour.LLRRLLR
