import Short25.LLLLRLLLRRLRRLLR
import Short62.Diagnostics

/-! This additional primitive word passes the negative phase test. -/
namespace AtlasFrontier.Short25.LLLLRLLLRRLRRLLR
open TurmiteLean.Highways TurmiteInterop.Itinerary LastFailure
set_option autoImplicit false

theorem rigid : Rigid band TurmiteInterop.blank 212 := proved.classified.outcome

theorem no_alternative : ¬ ∃ a, 0 < a ∧ a < (ant band).turns.length ∧ Agrees (ant band) 4 a := by
  intro alt
  have yes := (rotationTest_iff (ant band) 4).mpr alt
  have no : rotationTest (ant band) 4 = false := proved.noPhase
  rw [no] at yes
  contradiction

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 68550 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 68551 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn band.word (t+q) = relativeTurn band.word t) ↔
      68551 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 68551 ≤ S) ∧
    ((∃ q v, Good band.word S q v) ↔ 68553 ≤ S) :=
  proved.clock S

end AtlasFrontier.Short25.LLLLRLLLRRLRRLLR
