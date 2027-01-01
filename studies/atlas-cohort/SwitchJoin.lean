import Sweep56
import SwitchJoin.FiftySeven
import SwitchJoin.FiftyEight
import SwitchJoin.Handoff
import SwitchJoin.Entry
import SwitchJoin.Counts
import SwitchJoin.Overlap

/-! The period-124 switch, from blank. The three final segments
supply exactly the input previously left open by SwitchGuard. -/
namespace AtlasFrontier.SwitchGuard.Joined
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteInterop.Itinerary (scale)
open TurmiteLean.Highways.Frontier
open LastFailure LastFailure.Switch SwitchRecord
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] TurmiteInterop.walk

theorem final_run :
    Segment thin word LastSouth.at58750130 Candidate.proposed 2837326 :=
  FiftySeven.checked.append (FiftyEight.checked.append Handoff.checked)

theorem middle : Middle := Loss56.join_tail final_run Candidate.accepts

theorem hit : Entrance 62357192 := entrance middle

theorem histories :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) :=
  Switch56.histories (Loss56.interval.append final_run) Candidate.accepts

def entry : Short16.Entry := SwitchRecord.result middle

theorem primitive : AtlasCohort.primitive band.word.turns = true :=
  Opposite.SameRule.primitive

theorem classified : Classified band blank 62357192 124 1 true :=
  SwitchRecord.classified middle

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 62357191 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 62357192 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn band.word (t+q) = relativeTurn band.word t) ↔
      62357192 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 62357192 ≤ S) ∧
    Good band.word 62357192 124 (2,-2) ∧
    ((∃ q v, Good band.word S q v) → 62357192 ≤ S) := entry.clocks S

theorem schedule (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 62357192 ≤ S ∧ 0 < q ∧ 124 ∣ q ∧
      v = scale (2,-2) (q/124) ∧ Clear (q/124) (S-62357192) :=
  LastFailure.Switch.all hit S q v

theorem any_rectangle (S : Nat) :
    (∃ q v, Good band.word S q v) ↔
      62357192 ≤ S ∧ (S < 62357200 ∨ 62357314 ≤ S) := any_lag hit S

theorem all_multiples (S : Nat) :
    (∀ m, 0 < m → Good band.word S (124*m) (scale (2,-2) m)) ↔
    62357549 ≤ S := common hit S

theorem interruptions (S q : Nat) (v : Cell) :
    Interrupted band.word S q v ↔
      62357192 ≤ S ∧ (NE (S-62357192) q v ∨ SW (S-62357192) q v) :=
  interrupted hit S q v

theorem which_corner (S q : Nat) (v : Cell) (ne : Bool) (bad : Interrupted band.word S q v) :
    Opposite.Hit ne band.word S q v ↔
      (ne = true ∧ NE (S-62357192) q v) ∨ (ne = false ∧ SW (S-62357192) q v) :=
  side hit S q v ne bad

theorem lags_at (S q : Nat) (v : Cell) :
    Interrupted band.word S q v ↔
    62357192 ≤ S ∧ S < 62357549 ∧ q ∈ lags (S-62357192) ∧ v = scale (2,-2) (q/124) :=
  SwitchRecord.enumerate hit S q v

theorem simultaneous (S q r : Nat) (u v : Cell) :
    q < r ∧ Interrupted band.word S q u ∧ Interrupted band.word S r v ↔
    62357465 ≤ S ∧ S < 62357549 ∧ q = 496 ∧ r = 620 ∧ u = (8,-8) ∧ v = (10,-10) :=
  overlap hit S q r u v

theorem marks (i : Nat) (lo : 273 ≤ i) (hi : i < 357) :
    let (z,a,b) := contact i
    lower.AtCorner band.word (62357192+i) 496 z a ∧
    lower.AtCorner band.word (62357192+i) 620 (z.1,z.2-2) b ∧
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b :=
  parallel hit i lo hi

theorem no_fixed_corner : ¬ ∃ ne, ∀ m S, 0 < m →
    Gap (fun s => Good band.word s (124*m) (scale (2,-2) m)) 62357192 S →
    Opposite.Hit ne band.word S (124*m) (scale (2,-2) m) := switches middle

end AtlasFrontier.SwitchGuard.Joined
