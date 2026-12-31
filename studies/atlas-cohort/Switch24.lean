import Switch24.Entries
import Switch24.Seventeen
import Switch24.Eighteen
import Switch24.Nineteen
import Switch24.Twenty
import Switch24.TwentyOne
import Switch24.TwentyTwo
import Switch24.TwentyThree
import Switch24.TwentyFour

/-! The switch candidate from the verified two-visit loss to 24 × 2^20.
Only the final handoff and the statements about the late switch are conditional. -/
namespace AtlasFrontier.SwitchGuard.Switch24
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner TwentyFour
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem nextSeven : Segment thin word Coda.at17276019 at24117248 6841229 :=
  ((Seventeen.checked.append Eighteen.checked).append (Nineteen.checked.append Twenty.checked)).append
    ((TwentyOne.checked.append TwentyTwo.checked).append TwentyThree.checked)

theorem checked : Step24.Run := nextSeven.append TwentyFour.checked

theorem previous (i : Nat) (lt : i < 25165824) :
    (pos word blank i = (443,394) ↔ i ∈ [24792481,24792485]) ∧
    (pos word blank i = (446,395) ↔ i ∈ [24792491,24792495,24792499]) ∧
    (pos word blank i = (-246,521) ↔ i ∈ [24797647]) := by
  apply Step24.previous _ checked i lt
  rw [show 24117248 = 17276019+6841229 by decide,← join,Coda.reaches Switch16.checked Coda.checked]
  exact nextSeven.destination

theorem checkpoint :
    walk word blank 25165824 = decode thin at25165824 ∧
    ∀ i, i < 25165824 → permit (pos word blank i) = true :=
  ⟨Step24.at24 checked,Step24.safe checked⟩

theorem endpoint :
    pos word blank 25165824 = (-94,78) ∧ dir word blank 25165824 = .north := by
  rw [pos,dir,checkpoint.1]
  exact ⟨rfl,rfl⟩

theorem each (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ Step24.frontier sx sy ↔
    Extreme sx sy (Reached word 25165824) z ∧ rank (pos word blank) z 25165824 = v :=
  Step24.complete checked sx sy z v

theorem census (z : Cell) (v : Nat) :
    (z,v) ∈ Step24.all ↔ (∃ sx sy, Extreme sx sy (Reached word 25165824) z) ∧
    rank (pos word blank) z 25165824 = v := Step24.combined checked z v

theorem remaining : Middle ↔ Clean Step24.remainder ∧ Input Step24.remainder :=
  Step24.conditional checked

theorem join_tail {c : Snapshot}
    (tail : Segment thin word at25165824 c 36421632) (ok : probe c = true) :
    Middle := Step24.ready checked tail ok

theorem candidate
    (tail : Segment thin word at25165824 Candidate.proposed 36421632) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

theorem histories {c : Snapshot}
    (tail : Segment thin word at25165824 c 36421632) (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  Switch16.histories (checked.append tail) ok

end AtlasFrontier.SwitchGuard.Switch24
