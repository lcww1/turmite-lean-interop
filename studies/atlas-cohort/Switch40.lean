import Switch40.Checkpoint
import Switch40.ThirtyThree
import Switch40.ThirtyFour
import Switch40.ThirtyFive
import Switch40.ThirtySix
import Switch40.ThirtySeven
import Switch40.ThirtyEight
import Switch40.ThirtyNine
import Switch40.Forty

/-! The switch candidate from the verified joint loss to 40 × 2^20.
Only the final handoff and the statements about the late switch are conditional. -/
namespace AtlasFrontier.SwitchGuard.Switch40
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner Forty
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem checked : Step40.Run :=
  ((ThirtyThree.checked.append ThirtyFour.checked).append
    (ThirtyFive.checked.append ThirtySix.checked)).append
  ((ThirtySeven.checked.append ThirtyEight.checked).append
    (ThirtyNine.checked.append Forty.checked))

theorem checkpoint :
    walk word blank 41943040 = decode thin at41943040 ∧
    ∀ i, i < 41943040 → permit (pos word blank i) = true :=
  ⟨Step40.at40 checked,Step40.safe checked⟩

theorem endpoint :
    pos word blank 41943040 = (156,-52) ∧ dir word blank 41943040 = .south := by
  rw [pos,dir,checkpoint.1]
  exact ⟨rfl,rfl⟩

theorem each (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ Step40.frontier sx sy ↔
    Extreme sx sy (Reached word 41943040) z ∧ rank (pos word blank) z 41943040 = v :=
  Step40.complete checked sx sy z v

theorem census (z : Cell) (v : Nat) :
    (z,v) ∈ Step40.all ↔ (∃ sx sy, Extreme sx sy (Reached word 41943040) z) ∧
    rank (pos word blank) z 41943040 = v := Step40.combined checked z v

theorem remaining : Middle ↔ Clean Step40.remainder ∧ Input Step40.remainder :=
  Step40.conditional checked

theorem join_tail {c : Snapshot}
    (tail : Segment thin word at41943040 c 19644416) (ok : probe c = true) :
    Middle := Step40.ready checked tail ok

theorem candidate
    (tail : Segment thin word at41943040 Candidate.proposed 19644416) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

theorem histories {c : Snapshot}
    (tail : Segment thin word at41943040 c 19644416) (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  Switch32.histories (Loss32.interval.append (checked.append tail)) ok

end AtlasFrontier.SwitchGuard.Switch40
