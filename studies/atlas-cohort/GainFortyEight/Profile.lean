import GainFortyEight.Fixed
import GainFortyEight.Eligibility

/-! A log that answers all prefix queries may be much longer than any
one of its fixed-horizon profiles. Check this over finitely many anchors. -/
namespace AtlasFrontier.GainFortyEight.LLRRLLR
open TurmiteInterop GainForty.Records
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem profile_check : check (-169) 9 ledger = true := by decide +kernel

def final : List Cell :=
  [(-175,52),(-169,84),(-170,81),(-171,80),(-172,55),(-173,54),(-174,53),(-177,50),(-178,43)]

theorem final_eq {n : Nat} (late : 43190867 < n) : profile ledger n = final := by
  have bound : ledger.all (fun e => decide (e.1 ≤ 43190867)) = true := by decide +kernel
  have same : points ledger n = points ledger 50331648 := by
    apply points_congr
    intro e mem
    have := of_decide_eq_true (List.all_eq_true.mp bound e mem)
    omega
  rw [profile,same]
  decide +kernel

def nineTimes (n : Nat) : Bool := decide
  ((43159975 < n ∧ n ≤ 43160048) ∨ (43190819 < n ∧ n ≤ 43190845) ∨ 43190867 < n)

theorem nine_iff (n : Nat) :
    (profile ledger n).length = 9 ↔
    (43159975 < n ∧ n ≤ 43160048) ∨ (43190819 < n ∧ n ≤ 43190845) ∨ 43190867 < n := by
  have checked : (anchors ledger).all (fun m =>
      decide ((profile ledger m).length = 9) == nineTimes m) = true := by decide +kernel
  obtain ⟨m,mem,_,same⟩ := earlier ledger n
  have good := List.all_eq_true.mp checked m mem
  simp only [beq_iff_eq,nineTimes,decide_eq_decide] at good
  have a := same (43159975,(-174,51)) (by decide +kernel)
  have b := same (43160048,(-174,52)) (by decide +kernel)
  have c := same (43190819,(-174,53)) (by decide +kernel)
  have d := same (43190845,(-177,50)) (by decide +kernel)
  have e := same (43190867,(-178,43)) (by decide +kernel)
  rw [profile,points_congr same,← profile,good]
  omega

theorem upper {e : Nat × Cell} (mem : e ∈ ledger) : e.2.2 ≤ 84 := by
  have all : ledger.all (fun e => decide (e.2.2 ≤ 84)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

end AtlasFrontier.GainFortyEight.LLRRLLR
