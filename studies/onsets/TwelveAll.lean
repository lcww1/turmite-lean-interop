module

public import Twelve
public import Corner
public import Corner.Turns

@[expose] public section


/-! Changing the lag cannot advance any of the four thresholds.
See TWELVE-ALL.md for the argument and its hypotheses. -/

namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 32000000

namespace Verified.LLLLLRRLLRLL

def turnAt (t : Nat) : Rotor := (band.word.turns[(track t).read]?).getD .left

private theorem face (t : Nat) :
    (track (t+1)).heading = Parity.turn (turnAt t) (track t).heading := rfl

private theorem inject {a b : Rotor} {d : Side} (h : Parity.turn a d = Parity.turn b d) :
    a = b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

/-- Only the relative turn, without the position, heading or phase. -/
theorem turns_iff (T : Nat) : (∀ t, T ≤ t → turnAt (t+74) = turnAt t) ↔ 163 ≤ T := by
  constructor
  · intro h
    by_cases early : T ≤ 162
    · have diff := h 162 early
      change turnAt 236 = turnAt 162 at diff
      unfold turnAt at diff
      rw [split_at_162.2.2.1,split_at_162.2.2.2] at diff
      contradiction
    omega
  · intro h t ht
    have pose := (poses_iff T).mpr h
    have eq := (pose (t+1) (by omega)).2
    rw [show t+1+74 = (t+74)+1 by omega] at eq
    rw [face (t+74),face t,(pose t ht).2] at eq
    exact inject eq

/-- Two translations agree in velocity by comparing a common multiple.
An integral drift then forces the lag to be a positive multiple of 74. -/
theorem multiples {T q : Nat} {v : Cell} (pos : 0 < q)
    (path : ∀ t, T ≤ t → (track (t+q)).cell = shift v 1 (track t).cell) :
    ∃ k : Nat, q = 74 * (k+1) ∧ v = ((k:Int)+1,(k:Int)+1) := by
  have a := iterated_drift (f := fun t => (track t).cell) path (T+162) (by omega) 74
  have b := iterated_drift (f := fun t => (track t).cell)
    ((positions_iff 162).mpr (by decide)) (T+162) (by omega) q
  rw [Nat.mul_comm q] at a
  have eq := a.symm.trans b
  simp [shift] at eq
  exact ⟨v.1.toNat-1,by omega,Prod.ext (by simp;omega) (by simp;omega)⟩

theorem any_position {T q : Nat} {v : Cell} (pos : 0 < q)
    (path : ∀ t, T ≤ t → (track (t+q)).cell = shift v 1 (track t).cell) :
    162 ≤ T := by
  apply onset_bound (fun t => (track t).cell) (shift (1,1) 1) (shift v 1)
    _ _ pos positions_iff path
  · intro x y e
    simpa [shift,Prod.ext_iff] using e
  · intro x
    simp [shift] <;> omega

theorem any_turn {T q : Nat} (pos : 0 < q)
    (turns : ∀ t, T ≤ t → turnAt (t+q) = turnAt t) : 163 ≤ T :=
  onset_bound turnAt id id (fun _ _ h => h) (fun _ => rfl) pos turns_iff turns

theorem any_pose {T q : Nat} {v : Cell} (pos : 0 < q)
    (path : ∀ t, T ≤ t → (track (t+q)).cell = shift v 1 (track t).cell ∧
      (track (t+q)).heading = (track t).heading) : 163 ≤ T := by
  let move := fun (d : Cell) (x : Cell × Side) => (shift d 1 x.1,x.2)
  refine onset_bound (p := 74) (fun t => ((track t).cell,(track t).heading))
    (move (1,1)) (move v) ?_ ?_ pos ?_ ?_
  · intro x y e
    simpa [move,shift,Prod.ext_iff] using e
  · intro x
    simp [move,shift] <;> omega
  · intro S
    simpa only [move, Prod.mk.injEq] using poses_iff S
  · exact fun t ht => Prod.ext (path t ht).1 (path t ht).2

theorem any_event {T q : Nat} {v : Cell} (pos : 0 < q)
    (h : ∀ t, T ≤ t → (track (t+q)).observe = translate v 1 (track t).observe) :
    187 ≤ T := by
  apply onset_bound (fun t => (track t).observe) (translate (1,1) 1) (translate v 1)
    _ _ pos events_iff h
  · rintro ⟨x,h,s⟩ ⟨y,g,r⟩ e
    simpa [translate,shift,Prod.ext_iff] using e
  · intro x
    simp [translate,shift] <;> omega

/-- Reuse the arbitrary-lag corner obstruction on the original example. -/
theorem any_rectangle {T q : Nat} {v : Cell} {W : Panel}
    (r : Rectangle band.word T q v W) : 223 ≤ T := by
  refine Rectangle.corner_bound (w := band.word) (B := 187) (p := 74)
    (z := (1,-1)) (a := 222) (b := 254) events_iff first_rectangle.1
    ?_ (by decide) ?_ ?_ (by decide) (by decide) (by decide) r
  · change (track 261).symbols (2,0) ≠ (track 187).symbols (1,-1)
    rw [omitted_corner.2.1,omitted_corner.2.2]
    decide
  · rw [(Comparison.state_at seg222).1]
    rfl
  · rw [(Comparison.state_at seg254).1]
    rfl

/-- The four thresholds remain exact when both lag and drift may vary.
The turn-only observable has the same threshold as the pose. -/
theorem four_onsets_any_lag (T : Nat) :
    ((∃ q v, 0 < q ∧ ∀ t, T ≤ t →
        (track (t+q)).cell = shift v 1 (track t).cell) ↔ 162 ≤ T) ∧
    ((∃ q v, 0 < q ∧ ∀ t, T ≤ t →
        (track (t+q)).cell = shift v 1 (track t).cell ∧
        (track (t+q)).heading = (track t).heading) ↔ 163 ≤ T) ∧
    ((∃ q, 0 < q ∧ ∀ t, T ≤ t → turnAt (t+q) = turnAt t) ↔ 163 ≤ T) ∧
    ((∃ q v, 0 < q ∧ ∀ t, T ≤ t →
        (track (t+q)).observe = translate v 1 (track t).observe) ↔ 187 ≤ T) ∧
    ((∃ q v W, Rectangle band.word T q v W) ↔ 223 ≤ T) := by
  refine ⟨⟨?_,fun h => ⟨74,(1,1),by decide,(positions_iff T).mpr h⟩⟩,
    ⟨?_,fun h => ⟨74,(1,1),by decide,(poses_iff T).mpr h⟩⟩,
    ⟨?_,fun h => ⟨74,by decide,(turns_iff T).mpr h⟩⟩,
    ⟨?_,fun h => ⟨74,(1,1),by decide,(events_iff T).mpr h⟩⟩,
    ⟨?_,fun h => ⟨74,(1,1),(rectangles_iff T).mpr h⟩⟩⟩
  · rintro ⟨q,v,pos,h⟩
    exact any_position pos h
  · rintro ⟨q,v,pos,h⟩
    exact any_pose pos h
  · rintro ⟨q,pos,h⟩
    exact any_turn pos h
  · rintro ⟨q,v,pos,h⟩
    exact any_event pos h
  · rintro ⟨q,v,W,r⟩
    exact any_rectangle r

/-- The default branch of the turn selector is unreachable. -/
theorem valid_read (t : Nat) : (track t).read < 12 :=
  orbit_symbol_lt band.word t (track t).cell

theorem northeast : (track 364).cell = (6,6) := by
  have ok : At223.band.replay 74 At223.first = some At223.last := by decide +kernel
  have h : (departures At223.band 74 At223.first)[67]? = some (5,5) := by decide +kernel
  rw [departures_eq At223.entry ok, List.getElem?_map, List.getElem?_eq_getElem
    (by simp), List.getElem_range, Option.map_some, Option.some.injEq, run_orbit] at h
  change (track 290).cell = (5,5) at h
  have step := (positions_iff 162).mpr (by decide) 290 (by decide)
  rw [h] at step
  exact step

/-- A single panel kept at the same coordinates for the first 74 starts.
It must accommodate the tight box at 223 and also the arrival of (6,6)
as a departure at the end of the window starting at 291. -/
def Shared (W : Panel) := ∀ j, j < 74 → Rectangle band.word (223+j) 74 (1,1) W

theorem fixed_box :
    Shared ⟨2,-1,5,8⟩ ∧
    ∀ W, Shared W → (∀ z, Panel.Inside ⟨2,-1,5,8⟩ z → W.Inside z) ∧
      40 ≤ W.width * W.height := by
  constructor
  · intro j hj
    have margin : Rectangle band.word 223 74 (1,1) ⟨2,-1,5,8⟩ := Margin.certificate
    refine margin.delay ?_ j (by omega)
    intro i hi
    have e := first_rectangle.1.inside i hi
    simp only [Panel.Inside,shift] at e ⊢
    omega
  · intro W h
    have sw : W.Inside (2,-1) := (minimum_area_223 W (h 0 (by decide))).1 _ (by decide)
    have ne := (h 68 (by decide)).contains_time (i := 364) (by decide) (by decide)
    rw [northeast] at ne
    simp only [Panel.Inside] at sw ne
    constructor
    · intro z hz
      simp only [Panel.Inside] at hz ⊢
      omega
    · exact Nat.mul_le_mul (show 5 ≤ W.width by omega) (show 8 ≤ W.height by omega)

/-- The turn sequence alone has precisely the positive multiples of 74. -/
theorem turn_lags (T q : Nat) (pos : 0 < q) :
    (∀ t, T ≤ t → turnAt (t+q) = turnAt t) ↔ 163 ≤ T ∧ 74 ∣ q :=
  TurnGeometry.turn_periods (w := band.word) (d := (1,1)) rfl
    ((positions_iff 162).mpr (by decide)) turns_iff pos

end Verified.LLLLLRRLLRLL
end AtlasFrontier
