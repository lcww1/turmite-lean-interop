import Short30.LLLLLRLRRLLRLLR
import Short62.Diagnostics

/-! This additional primitive word passes the negative phase test. -/
namespace AtlasFrontier.Short30.LLLLLRLRRLLRLLR
open TurmiteLean.Highways TurmiteInterop.Itinerary LastFailure
set_option autoImplicit false

theorem rigid : Rigid band TurmiteInterop.blank 256 := proved.classified.outcome

theorem no_alternative : ¬ ∃ a, 0 < a ∧ a < (ant band).turns.length ∧ Agrees (ant band) 5 a := by
  intro alt
  have yes := (rotationTest_iff (ant band) 5).mpr alt
  have no : rotationTest (ant band) 5 = false := proved.noPhase
  rw [no] at yes
  contradiction

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 244644 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 244645 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn band.word (t+q) = relativeTurn band.word t) ↔
      244645 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 244646 ≤ S) ∧
    ((∃ q v, Good band.word S q v) ↔ 244646 ≤ S) :=
  proved.clock S

end AtlasFrontier.Short30.LLLLLRLRRLLRLLR
