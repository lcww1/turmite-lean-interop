import Switch48.Checkpoint
import Switch48.FortyThree
import Switch48.FortyFour
import Switch48.FortyFive
import Switch48.FortySix
import Switch48.FortySeven
import Switch48.FortyEight

/-! The switch candidate from the last of the 31 losses to 48 × 2^20.
Only the final handoff and the statements about the late switch are conditional. -/
namespace AtlasFrontier.SwitchGuard.Switch48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner FortyEight
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem checked : Step48.Run :=
  ((FortyThree.checked.append FortyFour.checked).append FortyFive.checked).append
    ((FortySix.checked.append FortySeven.checked).append FortyEight.checked)

theorem checkpoint :
    walk word blank 50331648 = decode thin at50331648 ∧
    ∀ i, i < 50331648 → permit (pos word blank i) = true :=
  ⟨Step48.at48 checked,Step48.safe checked⟩

theorem endpoint :
    pos word blank 50331648 = (168,566) ∧ dir word blank 50331648 = .north := by
  rw [pos,dir,checkpoint.1]
  exact ⟨rfl,rfl⟩

theorem each (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ Step48.frontier sx sy ↔
    Extreme sx sy (Reached word 50331648) z ∧ rank (pos word blank) z 50331648 = v :=
  Step48.complete checked sx sy z v

theorem census (z : Cell) (v : Nat) :
    (z,v) ∈ Step48.all ↔ (∃ sx sy, Extreme sx sy (Reached word 50331648) z) ∧
    rank (pos word blank) z 50331648 = v := Step48.combined checked z v

theorem remaining : Middle ↔ Clean Step48.remainder ∧ Input Step48.remainder :=
  Step48.conditional checked

theorem join_tail {c : Snapshot}
    (tail : Segment thin word at50331648 c 11255808) (ok : probe c = true) :
    Middle := Step48.ready checked tail ok

theorem candidate
    (tail : Segment thin word at50331648 Candidate.proposed 11255808) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

theorem histories {c : Snapshot}
    (tail : Segment thin word at50331648 c 11255808) (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  Switch40.histories (Loss40.interval.append (checked.append tail)) ok

end AtlasFrontier.SwitchGuard.Switch48
