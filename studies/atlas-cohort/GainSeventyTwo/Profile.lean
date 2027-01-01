import GainSeventyTwo.Incremental
import GainSeventyTwo.Shared

/-! The maximum single-prefix size is transient. The last record
occurs after a larger profile has already been displaced. -/
namespace AtlasFrontier.GainSeventyTwo.LLRRLLR
open TurmiteInterop GainForty.Records
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000

theorem measured :
    Incremental.run (-169) 18 71252643 71331190 0 [] ledger = true := by decide +kernel

theorem profile_check : check (-169) 18 ledger = true :=
  (Incremental.certify measured).1

def final : List Cell :=
  [(-172,91),(-171,92),(-173,90),(-178,73),(-187,46),(-175,84),(-177,80),(-189,30),(-186,57),(-182,61),(-183,60),(-185,58),(-188,45),(-180,71)]

theorem final_eq {n : Nat} (late : 71479979 < n) : profile ledger n = final := by
  have bound : ledger.all (fun e => decide (e.1 ≤ 71479979)) = true := by decide +kernel
  have same : points ledger n = points ledger 75497472 := by
    apply points_congr
    intro e mem
    have := of_decide_eq_true (List.all_eq_true.mp bound e mem)
    omega
  rw [profile,same]
  decide +kernel

theorem eighteen_iff (n : Nat) :
    (profile ledger n).length = 18 ↔ 71252643 < n ∧ n ≤ 71331190 :=
  (Incremental.certify measured).2 n

/-- Exact best y for each of the twenty-one western x cutoffs, in increasing x order. -/
def heights : List Int := [30,45,46,57,58,58,60,61,61,71,71,73,80,80,84,84,90,91,92,92,92]

theorem columns (i : Nat) (lt : i < 21) :
    let z : Cell := ((i:Int)-189,heights[i]'(by exact lt))
    ∀ y : Int, Answer final (z.1,y) ↔ y ≤ z.2 := by
  have test : ((List.range 21).all fun j =>
      (final.any fun a => decide (a.1 ≤ (j:Int)-189 ∧ heights[j]?.getD 0 ≤ a.2)) &&
      (final.all fun a => decide (a.1 ≤ (j:Int)-189 → a.2 ≤ heights[j]?.getD 0))) =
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

end AtlasFrontier.GainSeventyTwo.LLRRLLR
