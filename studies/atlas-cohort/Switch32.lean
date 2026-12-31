import Switch32.Checkpoint
import Switch32.TwentyEight
import Switch32.TwentyNine
import Switch32.Thirty
import Switch32.ThirtyOne
import Switch32.ThirtyTwo

/-! The switch candidate from the verified 27th loss to 32 × 2^20.
Only the final handoff and the statements about the late switch are conditional. -/
namespace AtlasFrontier.SwitchGuard.Switch32
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner ThirtyTwo
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem nextFour : Segment thin word EndSweep.at29136120 at32505856 3369736 :=
  (TwentyEight.checked.append TwentyNine.checked).append (Thirty.checked.append ThirtyOne.checked)

theorem checked : Step32.Run := nextFour.append ThirtyTwo.checked

theorem checkpoint :
    walk word blank 33554432 = decode thin at33554432 ∧
    ∀ i, i < 33554432 → permit (pos word blank i) = true :=
  ⟨Step32.at32 checked,Step32.safe checked⟩

theorem endpoint :
    pos word blank 33554432 = (182,354) ∧ dir word blank 33554432 = .south := by
  rw [pos,dir,checkpoint.1]
  exact ⟨rfl,rfl⟩

theorem each (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ Step32.frontier sx sy ↔
    Extreme sx sy (Reached word 33554432) z ∧ rank (pos word blank) z 33554432 = v :=
  Step32.complete checked sx sy z v

theorem census (z : Cell) (v : Nat) :
    (z,v) ∈ Step32.all ↔ (∃ sx sy, Extreme sx sy (Reached word 33554432) z) ∧
    rank (pos word blank) z 33554432 = v := Step32.combined checked z v

theorem remaining : Middle ↔ Clean Step32.remainder ∧ Input Step32.remainder :=
  Step32.conditional checked

theorem join_tail {c : Snapshot}
    (tail : Segment thin word at33554432 c 28033024) (ok : probe c = true) :
    Middle := Step32.ready checked tail ok

theorem candidate
    (tail : Segment thin word at33554432 Candidate.proposed 28033024) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

theorem histories {c : Snapshot}
    (tail : Segment thin word at33554432 c 28033024) (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  Switch24.histories (Losses.interval.append (checked.append tail)) ok

end AtlasFrontier.SwitchGuard.Switch32
