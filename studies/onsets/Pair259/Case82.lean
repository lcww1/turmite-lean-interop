module

public import Pair259.Lemmas
public import Pair259.Walk82
public import Eleven.Mirror

@[expose] public section


/-! Exact onsets and the sampled certificate for LLLLLLRLRLR. -/
namespace AtlasFrontier.Verified.LLLLLLRLRLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Comparison (mismatch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

abbrev Positions := Pair.Positions band.word 82
abbrev Poses := Pair.Poses band.word 82
abbrev Events := Pair.Events band.word 82
abbrev turnAt := relativeTurn band.word

private theorem state_at {s : TurmiteInterop.Replay.Snapshot} {t : Nat}
    (seg : grid.Segment (ant band) TurmiteInterop.Replay.initial s t) :
    (track t).cell = s.cell ∧ PowerTransfer.side (track t).heading = s.heading ∧
    (track t).symbols = grid.read s.board :=
  Comparison.state_at seg

theorem split_at_190 :
    (track 272).cell = shift (1,1) 1 (track 190).cell ∧
    (track 272).heading ≠ (track 190).heading ∧
    (track 190).read = 10 ∧ (track 272).read = 2 := by
  obtain ⟨x,h,a⟩ := state_at seg190
  obtain ⟨y,k,b⟩ := state_at seg272
  refine ⟨by rw [x,y]; decide +kernel,?_,?_⟩
  · intro same
    rw [same,h] at k
    exact (by decide : at190.heading ≠ at272.heading) k
  · unfold State.read
    rw [x,y,a,b]
    decide +kernel

theorem events : Events 209 := readings_of_entrance evidence.continuation entry

def discrepancies (t : Nat) : Option (Nat × Nat) :=
  if t = 202 then some (0,3)
  else if t = 204 then some (0,2)
  else if t = 208 then some (1,3)
  else none

theorem gap : Pair.Gap band.word 82 190 209 discrepancies := by
  refine ⟨by decide,?_,split_at_190.1,split_at_190.2.1,?_,?_,by decide,?_,events⟩
  · change (track 271).cell ≠ shift (1,1) 1 (track 189).cell
    rw [(state_at seg271).1,(state_at seg189).1]
    decide +kernel
  · change turnAt 272 ≠ turnAt 190
    unfold turnAt relativeTurn
    rw [split_at_190.2.2.1,split_at_190.2.2.2]
    decide +kernel
  · exact Comparison.sound (p := 82) (len := 18) (expected := discrepancies)
      seg191 seg273 (by decide +kernel)
  · intro i hi
    unfold discrepancies
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

/-- The complete mismatch table from the instant the headings synchronise. -/
theorem paired_reads (t : Nat) (ht : 191 ≤ t) :
    mismatch (track t).read (track (t+82)).read = discrepancies t := gap.paired_reads t ht

theorem positions_iff (T : Nat) : Positions T ↔ 190 ≤ T := gap.positions_iff T
theorem poses_iff (T : Nat) : Poses T ↔ 191 ≤ T := gap.poses_iff T

theorem turns_iff (T : Nat) :
    (∀ t, T ≤ t → turnAt (t+82) = turnAt t) ↔ 191 ≤ T := gap.turns_iff T

theorem events_iff (T : Nat) : Events T ↔ 209 ≤ T := gap.events_iff T

theorem omitted_corner :
    ¬ band.flag (1,-1) ∧ (track 209).symbols (1,-1) = 1 ∧
      (track 291).symbols (2,0) = 4 := by
  rw [(state_at seg209).2.2,(state_at seg291).2.2]
  decide +kernel

theorem forcing_departures :
    (track 258).cell = (1,3) ∧ (track 290).cell = (3,-1) := by
  rw [(state_at seg258).1,(state_at seg290).1]
  decide +kernel

theorem margin : Rectangle band.word 259 82 (1,1) ⟨2,-1,5,8⟩ := Margin.certificate

theorem all_rectangles (T : Nat) (ht : 259 ≤ T) :
    ∃ W, Rectangle band.word T 82 (1,1) W ∧ W.width = 5 ∧ W.height = 8 :=
  margin.all_later (Pair.room At259.certificate) T ht

/-- The original reported mirror spelling in McNamara's sampled test. -/
def reported : Word := ⟨[.right,.right,.right,.right,.right,.right,.left,.right,.left,.right,.left],by decide⟩

theorem mcnamara :
    Rectangle reported (190 + 3*82) 82 (-1,1) ⟨-7,1,4,7⟩ :=
  Mirror.rectangle At436.certificate

theorem returned :
    Rectangle band.word 436 82 (1,1) ⟨4,1,4,7⟩ := Mirror.rectangle mcnamara

theorem minimum_area_259 (W : Panel) (r : Rectangle band.word 259 82 (1,1) W) :
    (∀ z, At259.band.frame.Inside z → W.Inside z) ∧ 28 ≤ W.width * W.height := by
  have ok : At259.band.replay 82 At259.first = some At259.last := by decide +kernel
  exact Pair.minimum_box (x := 2) (y := -1) (h := 3) At259.entry ok r
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem minimum_area_436 (W : Panel) (r : Rectangle band.word 436 82 (1,1) W) :
    (∀ z, At436.band.frame.Inside z → W.Inside z) ∧ 28 ≤ W.width * W.height := by
  have ok : At436.band.replay 82 At436.first = some At436.last := by decide +kernel
  exact Pair.minimum_box (x := 4) (y := 1) (h := 2) At436.entry ok r
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AtlasFrontier.Verified.LLLLLLRLRLR

namespace AtlasFrontier.Verified.LLLLLLRLRLR
open TurmiteInterop
set_option autoImplicit false

/-- The *actual* blank walk has least observational lag 82.
The other possibilities in 'result' vary the initial tape. -/
theorem least_observation :
    LeastLag (ObsPeriod (machine (ant band) 10) (encode blank 10)) 82 :=
  (least_period_iff (by decide) (valid_blank (ant band)) ⟨[],fun _ _ => rfl⟩ 82).mp
    classified.least

private theorem exact_state (t : Nat) :
    walk (ant band) blank t = PowerTransfer.state (track t) := by
  change walk (PowerTransfer.word band.word) (PowerTransfer.state TurmiteLean.Highways.blank) t = _
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]

theorem translates_iff (T : Nat) :
    Translates (ant band) blank T 82 (1,1) ↔ 190 ≤ T := by
  rw [← positions_iff]
  unfold Translates Positions Pair.Positions pos
  simp only [exact_state,PowerTransfer.state,shift,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul]

private theorem sides {a b : TurmiteLean.Side} :
    PowerTransfer.side a = PowerTransfer.side b ↔ a = b := by
  cases a <;> cases b <;> simp [PowerTransfer.side]

theorem repeats_iff (T : Nat) :
    Repeats (ant band) blank T 82 (1,1) ↔ 209 ≤ T := by
  rw [← events_iff]
  unfold Repeats Events Pair.Events pos dir old
  simp only [exact_state,State.read,PowerTransfer.state,sides,shift,
    TurmiteLean.Highways.State.observe,TurmiteLean.Highways.State.read,
    TurmiteLean.Highways.Frontier.translate,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul,TurmiteLean.Highways.Reading.mk.injEq]

end AtlasFrontier.Verified.LLLLLLRLRLR
