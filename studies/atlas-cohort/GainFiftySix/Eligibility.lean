import GainFiftySix.Shared
import GainFortyEight

/-! At the first north exit the new frame and the old frame represent
the same full state. After the one-step sample stage, the guard checks
both record coverage and the absence of further sample departures. -/
namespace AtlasFrontier.GainFiftySix.LLRRLLR
open TurmiteInterop TurmiteInterop.SparseReplay GainForty.Records
open LastFailure.LLRRLLR (band)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] walk

theorem admissible (t : Nat) (z : Cell) (left : z.1 ≤ -169)
    (ok : permitted t z = true) : Reported ledger (t+1) z := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with h|⟨_,e,mem,le,west,north⟩
  · omega
  exact ⟨e,mem,by omega,west,north⟩

theorem checked50331648 : Scan ledger (-169) (ant band) grid0 50331648 at50331648 :=
  Scan.start GainFortyEight.replay GainFortyEight.coverage (by decide +kernel)

theorem transported : pad.check at53490032 after53490032 = true := by decide +kernel

theorem first : Irredundant 58720256 (-169) ledger :=
  first_sound (by decide +kernel)

theorem counts : ledger.length = 86 ∧ ledger.Nodup ∧
    ledger.getLast? = some (58338087,(-182,37)) := by decide +kernel

/-- Only this record can witness a departure in the sample quadrant.
This statement alone does not exclude a later revisit to the same site. -/
theorem top_record {e : Nat × Cell} (mem : e ∈ ledger) (north : 90 ≤ e.2.2) :
    e = (58337301,(-169,90)) := by
  have all : ledger.all (fun a => decide (90 ≤ a.2.2 → a = (58337301,(-169,90)))) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem) north

end AtlasFrontier.GainFiftySix.LLRRLLR
