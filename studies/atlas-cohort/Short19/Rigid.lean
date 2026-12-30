import Short19.LLRRLRRLRLRLR
import Short62.Diagnostics

/-! This additional primitive word passes the negative phase test. -/
namespace AtlasFrontier.Short19.LLRRLRRLRLRLR
open TurmiteLean.Highways TurmiteInterop.Itinerary LastFailure
set_option autoImplicit false

theorem rigid : Rigid band TurmiteInterop.blank 116 := proved.classified.outcome

theorem no_alternative : ¬ ∃ a, 0 < a ∧ a < (ant band).turns.length ∧ Agrees (ant band) 2 a := by
  intro alt
  have yes := (rotationTest_iff (ant band) 2).mpr alt
  have no : rotationTest (ant band) 2 = false := proved.noPhase
  rw [no] at yes
  contradiction

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 4146614 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 4146615 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn band.word (t+q) = relativeTurn band.word t) ↔
      4146615 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 4146620 ≤ S) ∧
    ((∃ q v, Good band.word S q v) ↔ 4146620 ≤ S) :=
  proved.clock S

end AtlasFrontier.Short19.LLRRLRRLRLRLR
