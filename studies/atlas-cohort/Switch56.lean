import Switch56.Checkpoint
import Switch56.Fifty
import Switch56.FiftyOne
import Switch56.FiftyTwo
import Switch56.FiftyThree
import Switch56.FiftyFour
import Switch56.FiftyFive
import Switch56.FiftySix

/-! The switch candidate from the consecutive northwest losses to 56 × 2^20.
Only the final handoff and the statements about the late switch are conditional. -/
namespace AtlasFrontier.SwitchGuard.Switch56
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner FiftySix
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem checked : Step56.Run :=
  ((Fifty.checked.append FiftyOne.checked).append FiftyTwo.checked).append
    ((FiftyThree.checked.append FiftyFour.checked).append (FiftyFive.checked.append FiftySix.checked))

theorem checkpoint :
    walk word blank 58720256 = decode thin at58720256 ∧
    ∀ i, i < 58720256 → permit (pos word blank i) = true :=
  ⟨Step56.at56 checked,Step56.safe checked⟩

theorem endpoint :
    pos word blank 58720256 = (36,452) ∧ dir word blank 58720256 = .north := by
  rw [pos,dir,checkpoint.1]
  exact ⟨rfl,rfl⟩

theorem each (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ Step56.frontier sx sy ↔
    Extreme sx sy (Reached word 58720256) z ∧ rank (pos word blank) z 58720256 = v :=
  Step56.complete checked sx sy z v

theorem census (z : Cell) (v : Nat) :
    (z,v) ∈ Step56.all ↔ (∃ sx sy, Extreme sx sy (Reached word 58720256) z) ∧
    rank (pos word blank) z 58720256 = v := Step56.combined checked z v

theorem remaining : Middle ↔ Clean Step56.remainder ∧ Input Step56.remainder :=
  Step56.conditional checked

theorem join_tail {c : Snapshot}
    (tail : Segment thin word at58720256 c 2867200) (ok : probe c = true) :
    Middle := Step56.ready checked tail ok

theorem candidate
    (tail : Segment thin word at58720256 Candidate.proposed 2867200) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

theorem histories {c : Snapshot}
    (tail : Segment thin word at58720256 c 2867200) (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  Switch48.histories (Loss48.interval.append (Gap48.extra.append (checked.append tail))) ok

end AtlasFrontier.SwitchGuard.Switch56
