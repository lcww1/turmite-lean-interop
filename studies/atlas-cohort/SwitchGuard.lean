import SwitchGuard.Landing
import SwitchGuard.Reframe
import SwitchGuard.Opening
import SwitchGuard.Second
import SwitchGuard.Third
import SwitchGuard.Fourth
import SwitchGuard.Fifth
import SwitchGuard.Sixth
import SwitchGuard.Seventh
import SwitchGuard.Eighth
import SwitchGuard.Approach
import SwitchGuard.Candidate
import Opposite

/-! Two verified pieces of the single-rule corner switch.
`opening` starts on the blank plane. `suffix` starts on a projection of a
numerical state. The unverified part is explicit in `Middle`. -/
namespace AtlasFrontier.SwitchGuard
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary (scale)
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem opening : Guarded permit grid word initial Fourth.at4194304 4194304 :=
  (Opening.checked.append Second.checked).append (Third.checked.append Fourth.checked)

theorem extension :
    Segment thin word Repacked.proposed Eighth.at8388608 4194304 :=
  (Fifth.checked.append Sixth.checked).append (Seventh.checked.append Eighth.checked)

theorem extended : walk word blank 8388608 = decode thin Eighth.at8388608 ∧
    ∀ i, i < 8388608 → permit (pos word blank i) = true := by
  constructor
  · rw [show 8388608 = 4194304+4194304 by decide,← join,opening.from_blank.1,
        repacked,extension.destination]
  intro i hi
  by_cases early : i < 4194304
  · exact opening.from_blank.2 i early
  have safe := (of_frame extension within).inside (i-4194304) (by omega)
  rw [← repacked,← opening.from_blank.1,pos,join,show 4194304+(i-4194304)=i by omega] at safe
  exact safe

theorem suffix : Late := Landing.forget Approach.checked

def startState := decode thin Eighth.at8388608

/-- Only the middle trajectory has to be supplied. It may leave the
storage frame as long as all of its departures avoid the forbidden sector. -/
structure Middle : Prop where
  safe : ∀ i, i < 53198848 → permit (pos word startState i) = true
  ready : Input (walk word startState 53198848)

theorem at_cut : Middle ↔
    (∀ i, i < 61587456 → permit (pos word blank i) = true) ∧
    Input (walk word blank 61587456) := by
  have eq : ∀ i, walk word startState i = walk word blank (8388608+i) := by
    intro i
    unfold startState
    rw [← extended.1,join]
  constructor
  · intro h
    constructor
    · intro i hi
      by_cases early : i < 8388608
      · exact extended.2 i early
      have part := h.safe (i-8388608) (by omega)
      rw [pos,eq,show 8388608+(i-8388608)=i by omega] at part
      exact part
    · have e := h.ready
      rw [eq] at e
      exact e
  · rintro ⟨safe,ready⟩
    refine ⟨?_,?_⟩
    · intro i hi
      rw [pos,eq]
      exact safe _ (by omega)
    · rw [eq]
      exact ready

/-- One can forget the full history of the remaining 53,198,848 moves.
The pose in Input puts the endpoint outside the sector. For this mixed
word the all-zero sector then also proves historical avoidance. -/
theorem state_only : Middle ↔
    let s := walk word startState 53198848
    Clean s ∧ Input s := by
  have eq : walk word startState 53198848 = walk word blank 61587456 := by
    unfold startState
    rw [← extended.1,join]
  dsimp only
  rw [at_cut,eq]
  constructor
  · rintro ⟨safe,hit⟩
    have finish : ¬ LastFailure.Switch.Approach.sector (pos word blank 61587456) := by
      unfold pos
      rw [← hit.cell]
      decide +kernel
    exact ⟨(clean_iff _ finish).mpr safe,hit⟩
  · rintro ⟨zero,hit⟩
    have finish : ¬ LastFailure.Switch.Approach.sector (pos word blank 61587456) := by
      unfold pos
      rw [← hit.cell]
      decide +kernel
    exact ⟨(clean_iff _ finish).mp zero,hit⟩

/-- Keep the checked opening and use cheaper unguarded replay.
Only the reduced 1,059-tile probe is needed at the far end. -/
theorem thin_bridge {c : Snapshot}
    (body : Segment thin word Eighth.at8388608 c 53198848)
    (ok : probe c = true) : Middle := by
  refine ⟨(of_frame body within).inside,?_⟩
  unfold startState
  rw [body.destination]
  exact compatible ok

theorem entrance (h : Middle) : Entrance 62357192 :=
  enter suffix 61587456 (at_cut.mp h).1 (at_cut.mp h).2

/-- An alternative which requires no per-step guard. The last two tile columns
of the suffix are fresh because the narrower frame excludes them. -/
theorem by_frame {c : Snapshot} (body : Segment thin word initial c 61587456)
    (ok : probe c = true) : Entrance 62357192 := narrow suffix body ok

theorem by_candidate (body : Segment thin word initial Candidate.proposed 61587456) :
    Entrance 62357192 := by_frame body Candidate.accepts

theorem switches (h : Middle) : ¬ ∃ side, ∀ m S, 0 < m →
    Gap (fun s => Good band.word s (124*m) (scale (2,-2) m)) 62357192 S →
    Opposite.Hit side band.word S (124*m) (scale (2,-2) m) :=
  Opposite.SameRule.switches (entrance h)

/-- The only departures in the southeast sector before the entrance
are also the only visits to its corner over the entire infinite walk. -/
theorem east_history (h : Middle) :
    (∀ i, i < 62357192 → (LastFailure.Switch.Approach.sector (Landing.X i) ↔
      i = 62357129 ∨ i = 62357133)) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) :=
  ⟨Landing.sector_only Approach.checked (t:=61587456) (at_cut.mp h),
   Landing.east_only Approach.checked (t:=61587456) (at_cut.mp h)⟩

theorem floor_of_body {c : Snapshot}
    (body : Segment thin word Eighth.at8388608 c 53198848) : Landing.Floor 61587456 := by
  intro y hy
  rw [show 61587456 = 8388608 + 53198848 by decide,← join,extended.1,body.destination]
  have out : ¬ thin.Inside (542,y) := by
    simp only [thin,Replay.Frame.Inside]
    omega
  change SparseReplay.read thin c.board (542,y) = 0
  simp [SparseReplay.read,out]

/-- A replay in the narrow frame gives both histories without any
extra sampling. The two adjacent sites below
are physical coordinates, independent of the choice of lag. -/
theorem both_histories {c : Snapshot}
    (body : Segment thin word Eighth.at8388608 c 53198848)
    (ok : probe c = true) :
    (∀ i, Landing.X i = (542,302) ↔ i = 62357128 ∨ i = 62357132) ∧
    (∀ i, Landing.X i = (543,302) ↔ i = 62357129 ∨ i = 62357133) ∧
    (∀ i, 8 ≤ i ∧ i < 122 →
      upper.AtCorner band.word (62357192+i) 124
        (if i < 38 then (542,302) else (543,302)) 2) := by
  have h := thin_bridge body ok
  have ready : Landing.Ready 61587456 := at_cut.mp h
  exact ⟨Landing.west_only Approach.checked ready (floor_of_body body),
    (east_history h).2,Landing.corners Approach.checked ready⟩

end AtlasFrontier.SwitchGuard
