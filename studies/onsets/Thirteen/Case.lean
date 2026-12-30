module

public import Corner.Gap
public import Thirteen.Walk

@[expose] public section


/-! Fixed-lag onsets, corner evidence and half-period obstruction for LLLLLLRRRRLRL. -/
namespace AtlasFrontier.Verified.LLLLLLRRRRLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Comparison (mismatch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

abbrev Positions := Translation.Positions band.word (2,2) 180
abbrev Poses := Translation.Poses band.word (2,2) 180
abbrev Events := Translation.Events band.word (2,2) 180
abbrev turnAt := relativeTurn band.word

private theorem state_at {s : TurmiteInterop.Replay.Snapshot} {t : Nat}
    (seg : grid.Segment (ant band) TurmiteInterop.Replay.initial s t) :
    (track t).cell = s.cell ∧ PowerTransfer.side (track t).heading = s.heading ∧
    (track t).symbols = grid.read s.board :=
  Comparison.state_at seg

theorem split_at_210 :
    (track 390).cell = shift (2,2) 1 (track 210).cell ∧
    (track 390).heading ≠ (track 210).heading ∧
    (track 210).read = 11 ∧ (track 390).read = 1 := by
  obtain ⟨x,h,a⟩ := state_at seg210
  obtain ⟨y,k,b⟩ := state_at seg390
  refine ⟨by rw [x,y]; decide +kernel,?_,?_⟩
  · intro same
    rw [same,h] at k
    exact (by decide : at210.heading ≠ at390.heading) k
  · unfold State.read
    rw [x,y,a,b]
    decide +kernel

theorem events : Events 233 := readings_of_entrance evidence.continuation entry

def discrepancies (t : Nat) : Option (Nat × Nat) :=
  if t = 222 then some (12,2)
  else if t = 224 then some (0,2)
  else if t = 230 then some (0,3)
  else if t = 232 then some (1,3)
  else none

theorem gap : Translation.Gap band.word (2,2) 180 210 233 discrepancies := by
  refine ⟨by decide,?_,split_at_210.1,split_at_210.2.1,?_,?_,by decide,?_,events⟩
  · change (track 389).cell ≠ shift (2,2) 1 (track 209).cell
    rw [(state_at seg389).1,(state_at seg209).1]
    decide +kernel
  · change turnAt 390 ≠ turnAt 210
    unfold turnAt relativeTurn
    rw [split_at_210.2.2.1,split_at_210.2.2.2]
    decide +kernel
  · exact Comparison.sound (p := 180) (len := 22) (expected := discrepancies)
      seg211 seg391 (by decide +kernel)
  · intro i hi
    unfold discrepancies
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega)]

/-- The complete mismatch table from the instant the headings synchronise. -/
theorem paired_reads (t : Nat) (ht : 211 ≤ t) :
    mismatch (track t).read (track (t+180)).read = discrepancies t := gap.paired_reads t ht

theorem positions_iff (T : Nat) : Positions T ↔ 210 ≤ T := gap.positions_iff T
theorem poses_iff (T : Nat) : Poses T ↔ 211 ≤ T := gap.poses_iff T

theorem turns_iff (T : Nat) :
    (∀ t, T ≤ t → turnAt (t+180) = turnAt t) ↔ 211 ≤ T := gap.turns_iff T

theorem events_iff (T : Nat) : Events T ↔ 233 ≤ T := gap.events_iff T

theorem omitted_corner :
    ¬ band.flag (1,-1) ∧ (track 233).symbols (1,-1) = 1 ∧
      (track 413).symbols (3,1) = 4 := by
  rw [(state_at seg233).2.2,(state_at seg413).2.2]
  decide +kernel

theorem forcing_departures :
    (track 290).cell = (1,3) ∧ (track 302).cell = (3,-1) := by
  rw [(state_at seg290).1,(state_at seg302).1]
  decide +kernel

/-- Ninety moves do not give the half-translation even at the
observation onset. -/
theorem half_lag : (track 323).cell ≠ shift (1,1) 1 (track 233).cell := by
  rw [(state_at seg323).1,(state_at seg233).1]
  decide +kernel

/-- All mismatches on the initial masked box. Only one is needed for
the obstruction to full rectangles. -/
theorem three_conflicts :
    (band.frame.cells.filter fun z => decide
      ((track 233).symbols z ≠ (track 413).symbols (shift (2,2) 1 z))) =
      [(1,-2),(2,-2),(1,-1)] := by
  rw [(state_at seg233).2.2,(state_at seg413).2.2]
  decide +kernel

theorem margin : Rectangle band.word 291 180 (2,2) ⟨2,-1,7,10⟩ := Margin.certificate

end AtlasFrontier.Verified.LLLLLLRRRRLRL

namespace AtlasFrontier.Verified.LLLLLLRRRRLRL
open TurmiteInterop
set_option autoImplicit false

/-- The *actual* blank walk has least observational lag 180.
The other possibilities in 'result' vary the initial tape. -/
theorem least_observation :
    LeastLag (ObsPeriod (machine (ant band) 12) (encode blank 12)) 180 :=
  (least_period_iff (by decide) (valid_blank (ant band)) ⟨[],fun _ _ => rfl⟩ 180).mp
    classified.least

private theorem exact_state (t : Nat) :
    walk (ant band) blank t = PowerTransfer.state (track t) := by
  change walk (PowerTransfer.word band.word) (PowerTransfer.state TurmiteLean.Highways.blank) t = _
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]

theorem translates_iff (T : Nat) :
    Translates (ant band) blank T 180 (2,2) ↔ 210 ≤ T := by
  rw [← positions_iff]
  unfold Translates Positions Translation.Positions pos
  simp only [exact_state,PowerTransfer.state,shift,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul]

private theorem sides {a b : TurmiteLean.Side} :
    PowerTransfer.side a = PowerTransfer.side b ↔ a = b := by
  cases a <;> cases b <;> simp [PowerTransfer.side]

theorem repeats_iff (T : Nat) :
    Repeats (ant band) blank T 180 (2,2) ↔ 233 ≤ T := by
  rw [← events_iff]
  unfold Repeats Events Translation.Events pos dir old
  simp only [exact_state,State.read,PowerTransfer.state,sides,shift,
    TurmiteLean.Highways.State.observe,TurmiteLean.Highways.State.read,
    TurmiteLean.Highways.Frontier.translate,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul,TurmiteLean.Highways.Reading.mk.injEq]

end AtlasFrontier.Verified.LLLLLLRRRRLRL
