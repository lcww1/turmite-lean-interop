module

public import Twelve.Margin
public import Twelve.Comparison
public import Twelve.Persistence

@[expose] public section


/-! Four distinct least entrance times for lag 74 and drift (1,1). -/
namespace AtlasFrontier.Verified.LLLLLRRLLRLL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Comparison (mismatch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private theorem state_at {s : TurmiteInterop.Replay.Snapshot} {t : Nat}
    (seg : grid.Segment (ant band) TurmiteInterop.Replay.initial s t) :
    (track t).cell = s.cell ∧ PowerTransfer.side (track t).heading = s.heading ∧
    (track t).symbols = grid.read s.board :=
  Comparison.state_at seg

abbrev Positions (T : Nat) : Prop :=
  ∀ t, T ≤ t → (track (t+74)).cell = shift (1,1) 1 (track t).cell

abbrev Poses (T : Nat) : Prop :=
  ∀ t, T ≤ t → (track (t+74)).cell = shift (1,1) 1 (track t).cell ∧
    (track (t+74)).heading = (track t).heading

abbrev Events (T : Nat) : Prop :=
  ∀ t, T ≤ t → (track (t+74)).observe = translate (1,1) 1 (track t).observe

theorem split_at_162 :
    (track 236).cell = shift (1,1) 1 (track 162).cell ∧
    (track 236).heading ≠ (track 162).heading ∧
    (track 162).read = 9 ∧ (track 236).read = 0 := by
  obtain ⟨x,h,a⟩ := state_at seg162
  obtain ⟨y,k,b⟩ := state_at seg236
  refine ⟨by rw [x,y];decide +kernel,?_,?_⟩
  · intro same
    rw [same,h] at k
    exact (by decide : at162.heading ≠ at236.heading) k
  · unfold State.read
    rw [x,y,a,b]
    decide +kernel

theorem events : Events 187 := readings_of_entrance evidence.continuation entry

/-- All mismatched read pairs after the headings synchronise. -/
def discrepancies (t : Nat) : Option (Nat × Nat) :=
  if t = 178 then some (10,1)
  else if t = 180 then some (0,1)
  else if t = 186 then some (11,2)
  else none

/-- The poses agree for 24 steps before all the readings do. -/
theorem bridge (t : Nat) (lo : 163 ≤ t) (hi : t < 187) :
    (track (t+74)).cell = shift (1,1) 1 (track t).cell ∧
    (track (t+74)).heading = (track t).heading ∧
    mismatch (track t).read (track (t+74)).read = discrepancies t :=
  Comparison.sound (p := 74) (len := 24) (expected := discrepancies)
    seg163 seg237 (by decide +kernel) t lo hi

private theorem project {x y : State}
    (h : y.observe = translate (1,1) 1 x.observe) :
    (y.cell = shift (1,1) 1 x.cell ∧ y.heading = x.heading) ∧ y.read = x.read :=
  ⟨⟨congrArg Reading.cell h,congrArg Reading.heading h⟩,congrArg Reading.symbol h⟩

theorem paired_reads (t : Nat) (ht : 163 ≤ t) :
    mismatch (track t).read (track (t+74)).read = discrepancies t := by
  by_cases early : t < 187
  · exact (bridge t ht early).2.2
  have same := (project (events t (by omega))).2
  rw [same,mismatch,ite_eq_left rfl]
  unfold discrepancies
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem poses_iff (T : Nat) : Poses T ↔ 163 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ 162
    · exact False.elim (split_at_162.2.1 (h 162 early).2)
    omega
  · intro start t ht
    by_cases early : t < 187
    · have e := bridge t (by omega) early
      exact ⟨e.1,e.2.1⟩
    exact (project (events t (by omega))).1

theorem positions_iff (T : Nat) : Positions T ↔ 162 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ 161
    · have e : (track 235).cell = shift (1,1) 1 (track 161).cell := h 161 early
      rw [(state_at seg235).1,(state_at seg161).1] at e
      exact False.elim ((by decide : at235.cell ≠ shift (1,1) 1 at161.cell) e)
    omega
  · intro start t ht
    by_cases early : t = 162
    · subst t
      exact split_at_162.1
    exact ((poses_iff 163).mpr (by decide) t (by omega)).1

theorem events_iff (T : Nat) : Events T ↔ 187 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ 186
    · have same := (project (h 186 early)).2
      have bad := paired_reads 186 (by decide)
      rw [same,mismatch,ite_eq_left rfl] at bad
      exact False.elim ((by decide : none ≠ discrepancies 186) bad)
    omega
  · exact fun h t ht => events t (by omega)

/-- The single omitted southwest corner has phase zero, while its
translated copy one period later has phase three. -/
theorem omitted_corner :
    band.frame.cells.filter (fun x => !decide (band.flag x)) = [(1,-1)] ∧
    (track 187).symbols (1,-1) = 0 ∧ (track 261).symbols (2,0) = 3 := by
  rw [(state_at seg187).2.2,(state_at seg261).2.2]
  decide +kernel

/-- The same two departures force every rectangle in the 36-step gap
to contain the conflicting corner, independently of origin and size. -/
theorem no_rectangle (T : Nat) (W : Panel) (lo : 187 ≤ T) (hi : T ≤ 222) :
    ¬ Rectangle band.word T 74 (1,1) W := by
  intro r
  have bad : (track (187+74)).symbols (shift (1,1) 1 (1,-1)) ≠ (track 187).symbols (1,-1) := by
    change (track 261).symbols (2,0) ≠ (track 187).symbols (1,-1)
    rw [omitted_corner.2.1,omitted_corner.2.2]
    decide
  have a : W.Inside (track 222).cell := r.contains_time hi (by omega)
  have b : W.Inside (track 254).cell := r.contains_time (by omega) (by omega)
  rw [(state_at seg222).1] at a
  rw [(state_at seg254).1] at b
  change W.Inside (1,3) at a
  change W.Inside (3,-1) at b
  exact r.excludes_conflict events bad lo (1,-1) 0 (by simp) ⟨a.1,a.2.1,b.2.2⟩

theorem first_rectangle :
    Rectangle band.word 223 74 (1,1) ⟨2,-1,4,7⟩ ∧
    ∀ T W, Rectangle band.word T 74 (1,1) W → 223 ≤ T := by
  refine ⟨At223.certificate,?_⟩
  intro T W r
  have lower := (events_iff T).mp r.readings
  by_cases e : T ≤ 222
  · exact False.elim (no_rectangle T W lower e r)
  omega

/-- The quantifier is over all axis-aligned panels, separately at each start. -/
theorem rectangles_iff (T : Nat) :
    (∃ W, Rectangle band.word T 74 (1,1) W) ↔ 223 ≤ T := by
  constructor
  · rintro ⟨W,h⟩
    exact first_rectangle.2 T W h
  · intro ht
    obtain ⟨W,h,_⟩ := all_rectangles T ht
    exact ⟨W,h⟩

/-- Exact onsets from the blank tape at fixed lag and displacement. -/
theorem four_onsets :
    (∀ T, Positions T ↔ 162 ≤ T) ∧
    (∀ T, Poses T ↔ 163 ≤ T) ∧
    (∀ T, Events T ↔ 187 ≤ T) ∧
    (∀ T, (∃ W, Rectangle band.word T 74 (1,1) W) ↔ 223 ≤ T) :=
  ⟨positions_iff,poses_iff,events_iff,rectangles_iff⟩

end AtlasFrontier.Verified.LLLLLRRLLRLL
