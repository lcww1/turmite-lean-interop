import GainFortyEight.Scan
import GainFortyEight.Shared
import GainForty.Guard

/-! Starting with three certified records, test each new proposed entry
at the beginning of its own guarded stage. -/
namespace AtlasFrontier.GainFortyEight.LLRRLLR
open TurmiteInterop TurmiteInterop.SparseReplay GainForty.Records
open LastFailure.LLRRLLR (band)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] walk

theorem admissible (t : Nat) (z : Cell) (left : z.1 ≤ -169)
    (ok : permitted t z = true) : Reported ledger (t+1) z := by
  simp only [permitted,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with h|⟨e,mem,le,west,north⟩
  · omega
  exact ⟨e,mem,by omega,west,north⟩

theorem checked42074112 : Scan ledger (-169) (ant band) grid 42074112 at42074112 :=
  Scan.start GainForty.LLRRLLR.replay GainForty.coverage (by decide +kernel)

theorem first : Irredundant 50331648 (-169) ledger :=
  first_sound (by decide +kernel)

theorem counts : ledger.length = 55 ∧ ledger.Nodup ∧
    ledger.getLast? = some (43190867,(-178,43)) := by decide +kernel

end AtlasFrontier.GainFortyEight.LLRRLLR
