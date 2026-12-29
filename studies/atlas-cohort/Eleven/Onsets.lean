import Eleven.Walk

/-! Exact onset times for lag 156 and drift (2,2). -/
namespace AtlasFrontier.Verified.LLLLLLLLRRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 1024
set_option maxHeartbeats 500000

private theorem state_at {s : TurmiteInterop.Replay.Snapshot} {t : Nat}
    (seg : grid.Segment (ant band) TurmiteInterop.Replay.initial s t) :
    (track t).cell = s.cell ∧ PowerTransfer.side (track t).heading = s.heading ∧
    (track t).symbols = grid.read s.board := by
  have endpt := seg.from_blank.1
  change TurmiteInterop.walk (PowerTransfer.word band.word) (PowerTransfer.state blank) t = _ at endpt
  rw [PowerTransfer.walk_eq,Memory.walk_blank] at endpt
  exact ⟨congrArg TurmiteInterop.State.cell endpt,congrArg TurmiteInterop.State.heading endpt,
    congrArg TurmiteInterop.State.symbols endpt⟩

abbrev Positions (T : Nat) : Prop :=
  ∀ t, T ≤ t → (track (t+156)).cell = shift (2,2) 1 (track t).cell

abbrev Poses (T : Nat) : Prop :=
  ∀ t, T ≤ t → (track (t+156)).cell = shift (2,2) 1 (track t).cell ∧
    (track (t+156)).heading = (track t).heading

abbrev Events (T : Nat) : Prop :=
  ∀ t, T ≤ t → (track (t+156)).observe = translate (2,2) 1 (track t).observe

theorem split_at_178 :
    (track 334).cell = shift (2,2) 1 (track 178).cell ∧
    (track 334).heading ≠ (track 178).heading ∧
    (track 178).read = 10 ∧ (track 334).read = 5 := by
  obtain ⟨x,h,a⟩ := state_at seg178
  obtain ⟨y,k,b⟩ := state_at seg334
  refine ⟨by rw [x,y];decide +kernel,?_,?_⟩
  · intro same
    rw [same,h] at k
    exact (by decide : at178.heading ≠ at334.heading) k
  · unfold State.read
    rw [x,y,a,b]
    decide +kernel

theorem events : Events 179 := by
  intro t ht
  by_cases early : t = 179
  · subst t
    exact Zone.fromBlank evidence.continuation entry 1 0 (by decide)
  exact At180.certificate.readings t (by omega)

private theorem pose_of_event {x y : State}
    (h : y.observe = translate (2,2) 1 x.observe) :
    y.cell = shift (2,2) 1 x.cell ∧ y.heading = x.heading :=
  ⟨congrArg Reading.cell h,congrArg Reading.heading h⟩

theorem positions_iff (T : Nat) : Positions T ↔ 178 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ 177
    · have e : (track 333).cell = shift (2,2) 1 (track 177).cell := h 177 early
      rw [(state_at seg333).1,(state_at seg177).1] at e
      exact False.elim ((by decide : at333.cell ≠ shift (2,2) 1 at177.cell) e)
    omega
  · intro start t ht
    by_cases early : t = 178
    · subst t
      exact split_at_178.1
    exact (pose_of_event (events t (by omega))).1

theorem poses_iff (T : Nat) : Poses T ↔ 179 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ 178
    · exact False.elim (split_at_178.2.1 (h 178 early).2)
    omega
  · intro start t ht
    have e := events t (by omega)
    exact pose_of_event e

theorem events_iff (T : Nat) : Events T ↔ 179 ≤ T := by
  constructor
  · intro h
    exact (poses_iff T).mp fun t ht =>
      pose_of_event (h t ht)
  · exact fun h t ht => events t (by omega)

/-- A full 5 × 7 footprint except its single southwest corner.
A full test fails even though the actual observations translate. -/
theorem omitted_corner :
    band.frame.cells.filter (fun x => !decide (band.flag x)) = [(1,-1)] ∧
    (track 179).symbols (1,-1) = 0 ∧ (track 335).symbols (3,1) = 6 := by
  rw [(state_at seg179).2.2,(state_at seg335).2.2]
  decide +kernel

/-- No axis-parallel enlargement or change of origin can repair the mismatch. -/
theorem no_rectangle_179 (W : Panel) : ¬ Rectangle band.word 179 156 (2,2) W := by
  intro r
  have a : W.Inside (track 179).cell := r.inside 0 (by decide)
  have b : W.Inside (track 185).cell := r.inside 6 (by decide)
  have c : W.Inside (track 182).cell := r.inside 3 (by decide)
  rw [(state_at seg179).1] at a
  rw [(state_at seg185).1] at b
  rw [(state_at seg182).1] at c
  change W.Inside (2,-1) at a
  change W.Inside (1,0) at b
  change W.Inside (3,1) at c
  have sw : W.Inside (1,-1) := ⟨b.1,b.2.1,a.2.2⟩
  have e := r.overlap (1,-1) sw c
  rw [show shift (2,2) 1 (1,-1) = (3,1) by decide,show 179+156=335 by decide] at e
  change (track 335).symbols (3,1) = (track 179).symbols (1,-1) at e
  rw [omitted_corner.2.1,omitted_corner.2.2] at e
  contradiction

theorem first_rectangle :
    Rectangle band.word 180 156 (2,2) ⟨1,0,5,6⟩ ∧
    ∀ T W, Rectangle band.word T 156 (2,2) W → 180 ≤ T := by
  refine ⟨At180.certificate,?_⟩
  intro T W r
  have lower := (events_iff T).mp r.readings
  by_cases e : T = 179
  · subst T
    exact False.elim (no_rectangle_179 W r)
  omega

end AtlasFrontier.Verified.LLLLLLLLRRR
