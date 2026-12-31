import GainSixtyFour.Shared
import GainFiftySix

/-! At the first south exit, padding moves all tile rows up one
index while preserving the entire decoded state. -/
namespace AtlasFrontier.GainSixtyFour.LLRRLLR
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

theorem checked58720256 : Scan ledger (-169) (ant band) grid0 58720256 at58720256 :=
  Scan.start GainFiftySix.replay GainFiftySix.coverage (by decide +kernel)

theorem transported : pad.check at64579486 after64579486 = true := by decide +kernel

theorem first : Irredundant 67108864 (-169) ledger :=
  first_sound (by decide +kernel)

theorem counts : ledger.length = 124 ∧ ledger.Nodup ∧
    ledger.getLast? = some (64561057,(-183,54)) := by decide +kernel

def dry (z : Cell) : Bool :=
  decide (-168 < z.1 ∨ (-169 < z.1 ∧ z.2 < 94) ∨ z.2 < 90)

theorem restricted {t n : Nat} {a b : Snapshot} {f : Replay.Frame}
    (proof : GuardedReplay.Guarded (permitted t) f (ant band) a b n) :
    GuardedReplay.Guarded dry f (ant band) a b n := by
  apply proof.weaken
  intro z _ ok
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,dry] at ok ⊢
  omega

end AtlasFrontier.GainSixtyFour.LLRRLLR
