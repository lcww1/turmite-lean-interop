import TurmiteInterop.FirstSquare
import TurmiteInterop.CornerLifetime
import Switch16.Ninth
import Switch16.Tenth
import Switch16.Eleventh
import Switch16.Twelfth
import Switch16.Thirteenth
import Switch16.Fourteenth
import Switch16.Fifteenth
import Switch16.Lifetime
import Switch16.Coda

/-! The 2^24 checkpoint, a continuation to the loss of (376,341), and a
conditional comparison to the later switch. Times are physical moves
from the blank, north-facing start. -/
namespace AtlasFrontier.SwitchGuard.Switch16
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem nextSeven :
    Segment thin word Eighth.at8388608 Sixteenth.at15728640 7340032 :=
  ((Ninth.checked.append Tenth.checked).append (Eleventh.checked.append Twelfth.checked)).append
    ((Thirteenth.checked.append Fourteenth.checked).append Fifteenth.checked)

theorem at15 : walk word blank 15728640 = decode thin Sixteenth.at15728640 := by
  rw [show 15728640 = 8388608+7340032 by decide,← join,extended.1,nextSeven.destination]

theorem checked : Advance.Run := nextSeven.append Sixteenth.checked

theorem checkpoint :
    walk word blank 16777216 = decode thin Sixteenth.at16777216 ∧
    ∀ i, i < 16777216 → permit (pos word blank i) = true :=
  ⟨Advance.prefix16 checked,Advance.guard checked⟩

theorem each (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ Advance.frontier sx sy ↔
    Extreme sx sy (Reached word 16777216) z ∧ rank (pos word blank) z 16777216 = v :=
  Advance.complete checked sx sy z v

theorem census (z : Cell) (v : Nat) :
    (z,v) ∈ Advance.all ↔ (∃ sx sy, Extreme sx sy (Reached word 16777216) z) ∧
    rank (pos word blank) z 16777216 = v := Advance.combined checked z v

theorem exception :
    Extreme true false (Reached word 16777216) (376,341) ∧
    rank (pos word blank) (376,341) 16777216 = 2 := Advance.exception checked

/-- For the 21 saturated points, the next departure there suffices to
rule out any subsequent extremality in the same direction. -/
theorem saturated {sx sy : Bool} {z : Cell} (mem : (z,3) ∈ Advance.frontier sx sy)
    {j : Nat} (after : 16777216 ≤ j) (hit : pos word blank j = z)
    {u : Nat} (later : j < u) : ¬ Extreme sx sy (Reached word u) z := by
  obtain ⟨e,count⟩ := (each sx sy z 3).mp mem
  have full := (Landing.first_three.local_count e.exposed).1.symm.trans count
  exact fun ext => Landing.first_three.lost e full after hit later ext.exposed

theorem lifetime (t : Nat) :
    Extreme true false (Reached word t) (376,341) ↔ 16329027 ≤ t ∧ t < 17276019 :=
  Coda.lifetime checked at15 Coda.checked t

theorem four (i : Nat) (hi : i ≤ 17276236) :
    pos word blank i = (376,341) ↔
    i = 16329027 ∨ i = 16329031 ∨ i = 17276103 ∨ i = 17276235 :=
  Coda.four checked at15 Coda.checked i hi

theorem loss :
    pos word blank 17276019 = (376,331) ∧ old word blank 17276103 = 2 ∧
    old word blank 17276235 = 3 ∧ pos word blank 17276236 = (376,340) := by
  have same (i : Nat) : walk word blank (17276019+i) = walk word Coda.state i := by
    rw [← join,Coda.reaches checked Coda.checked]
  change (walk word blank 17276019).cell = _ ∧ (walk word blank (17276019+84)).read = _ ∧
    (walk word blank (17276019+216)).read = _ ∧ (walk word blank (17276019+217)).cell = _
  rw [same 84,same 216,same 217,Coda.reaches checked Coda.checked]
  exact ⟨rfl,Coda.turns⟩

theorem early (i : Nat) (hi : i < 30) :
    Twins.actual (16329015+i) = Twins.fetch Twins.early i := Twins.first at15 i hi

theorem comparison (h : Middle) (i : Nat) (hi : i < 30) :
    Twins.pattern i (Twins.actual (16329015+i)) (Twins.actual (62357117+i)) :=
  Twins.comparison at15 h i hi

theorem remaining : Middle ↔ Clean Advance.remainder ∧ Input Advance.remainder :=
  Advance.conditional checked

/-- The guarded continuation is also usable as a checkpoint. -/
def rest := walk word Coda.state 44311437

theorem shorter : Middle ↔ Clean rest ∧ Input rest := by
  rw [remaining]
  have same : Advance.remainder = rest := by
    unfold Advance.remainder rest
    rw [← checkpoint.1,← Coda.reaches checked Coda.checked,join,join]
  rw [same]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word Coda.at17276019 c 44311437) (ok : probe c = true) :
    Middle := Advance.ready checked (Coda.checked.segment.append tail) ok

/-- The proposed checkpoint remains a target, never an axiom. -/
theorem candidate
    (tail : Segment thin word Coda.at17276019 Candidate.proposed 44311437) :
    Entrance 62357192 :=
  entrance (join_tail tail Candidate.accepts)

/-- The cut condition alone suffices for the eastern mark. -/
theorem east (h : Middle) (i : Nat) :
    pos word blank i = (543,302) ↔ i = 62357129 ∨ i = 62357133 :=
  (east_history h).2 i

/-- The missing western history can be tested at any one of 848 cells.
The tested event includes the landing at the cut. -/
theorem west_iff (h : Middle) (y : Int) (lo : -545 ≤ y) (hi : y ≤ 302) :
    (∀ i, pos word blank i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ↔
    ¬ Reached word 61587456 (542,y) :=
  Landing.west_iff Approach.checked (t:=61587456) (at_cut.mp h) y lo hi

theorem histories {c : Snapshot}
    (tail : Segment thin word Coda.at17276019 c 44311437) (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  both_histories (checked.append (Coda.checked.segment.append tail)) ok

theorem sharp {t : Nat} {sx sy : Bool} {z : Cell}
    (extreme : Extreme sx sy (Reached word t) z) :
    rank (pos word blank) z t = ink word blank t z ∧
    rank (pos word blank) z t ≤ 3 ∧
    ∃ p, Extreme sx sy (Reached word 12) p ∧ rank (pos word blank) p 12 = 3 := by
  obtain ⟨eq,le⟩ := Landing.first_three.local_count extreme.exposed
  exact ⟨eq,le,Landing.first_three.sharp sx sy⟩

end AtlasFrontier.SwitchGuard.Switch16
