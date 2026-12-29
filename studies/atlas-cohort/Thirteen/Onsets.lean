import Thirteen.Case
import Corner
import Corner.Turns

/-! All possible lags, including the obstruction to an odd multiple of 90.
The corner proof does not require the sharper period calculation. -/
namespace AtlasFrontier

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

/-- An eventual translation already holds on any translating tail.
Advance by sufficiently many reference blocks, then cancel. -/
theorem translation_on_tail {f : Nat → Cell} {B T p q : Nat} {d v : Cell}
    (hp : 0 < p) (base : ∀ t, B ≤ t → f (t+p) = shift d 1 (f t))
    (later : ∀ t, T ≤ t → f (t+q) = shift v 1 (f t)) (t : Nat) (ht : B ≤ t) :
    f (t+q) = shift v 1 (f t) := by
  have bound := Nat.le_mul_of_pos_left T hp
  have eq := later (t+p*T) (by omega)
  rw [Nat.add_right_comm,iterated_drift base _ (by omega),iterated_drift base _ ht] at eq
  simp [shift,Prod.ext_iff] at eq ⊢
  omega

namespace Verified.LLLLLLRRRRLRL
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

/-- The weaker bound 90 ≤ q suffices to see both departures. -/
theorem any_rectangle {T q : Nat} {v : Cell} {W : Panel}
    (r : Rectangle band.word T q v W) : 291 ≤ T := by
  refine Rectangle.corner_bound_projected (u := 2) (z := (1,-1)) (a := 290) (b := 302)
    (w := band.word) (d := (2,2)) (p := 180) (B := 233) Prod.fst (by simp [shift])
    rfl (by decide) events_iff At291.certificate ?_ (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) r
  · have e : (track 413).symbols (3,1) ≠ (track 233).symbols (1,-1) := by
      rw [omitted_corner.2.1,omitted_corner.2.2]
      decide
    simpa [track,shift] using e
  · have h := congrArg Prod.fst forcing_departures.1
    exact h
  · have h := congrArg Prod.snd forcing_departures.2
    exact h

/-- Lag and drift parametrized by a positive number of 180-step blocks. -/
def Allowed (q : Nat) (v : Cell) : Prop :=
  ∃ n : Nat, q = 180*(n+1) ∧ v = (2*((n:Int)+1),2*((n:Int)+1))

theorem multiples {T q : Nat} {v : Cell} (pos : 0 < q)
    (path : Translation.Positions band.word v q T) : Allowed q v := by
  have base := (positions_iff 210).mpr (Nat.le_refl _)
  have a := iterated_drift (f := fun i => (track i).cell) path (T+210) (by omega) 180
  have b := iterated_drift (f := fun i => (track i).cell) base (T+210) (by omega) q
  rw [Nat.mul_comm q] at a
  have speed := a.symm.trans b
  simp [shift] at speed
  by_cases even : q % 180 = 0
  · exact ⟨q/180-1,by omega, Prod.ext (by simp; omega) (by simp; omega)⟩
  have eq := translation_on_tail (f := fun i => (track i).cell)
    (p := 180) (by decide) base path 233 (by decide)
  rw [show 233+q = 323+180*(q/180) by omega,
    iterated_drift (f := fun i => (track i).cell) base _ (by omega)] at eq
  apply False.elim
  apply half_lag
  simp [shift,Prod.ext_iff] at eq ⊢
  omega

theorem position_lags (T q : Nat) (v : Cell) (pos : 0 < q) :
    Translation.Positions band.word v q T ↔ 210 ≤ T ∧ Allowed q v := by
  constructor
  · intro h
    exact ⟨(any_position_iff (by decide) positions_iff T).mp ⟨q,v,pos,h⟩,multiples pos h⟩
  · rintro ⟨lo,n,rfl,rfl⟩ t ht
    have e := iterated_drift (f := fun i => (track i).cell) ((positions_iff T).mpr lo) t ht (n+1)
    exact e.trans (by simp [shift];omega)

private theorem repeat_eq {α : Type} {f : Nat → α} {T : Nat}
    (h : ∀ t, T ≤ t → f (t+180) = f t) (t : Nat) (ht : T ≤ t) (n : Nat) :
    f (t+180*n) = f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

theorem pose_lags (T q : Nat) (v : Cell) (pos : 0 < q) :
    Translation.Poses band.word v q T ↔ 211 ≤ T ∧ Allowed q v := by
  constructor
  · intro h
    exact ⟨(any_pose_iff (by decide) poses_iff T).mp ⟨q,v,pos,h⟩,
      multiples pos (T := T) (fun t ht => (h t ht).1)⟩
  · rintro ⟨lo,h⟩ t ht
    refine ⟨(position_lags T q v pos).mpr ⟨by omega,h⟩ t ht,?_⟩
    obtain ⟨n,rfl,_⟩ := h
    exact repeat_eq (T := T) (f := fun i => (track i).heading)
      (fun i hi => ((poses_iff T).mpr lo i hi).2) t ht (n+1)

theorem turn_lags (T q : Nat) (pos : 0 < q) :
    (∀ t, T ≤ t → turnAt (t+q) = turnAt t) ↔ 211 ≤ T ∧ 180 ∣ q := by
  constructor
  · intro h
    obtain ⟨v,eq⟩ := (TurnGeometry.turns_iff_pose (w := band.word) (d := (2,2))
      (by decide) ((positions_iff 210).mpr (Nat.le_refl _)) (T := T) (q := q)).mp h
    obtain ⟨lo,n,rfl,_⟩ := (pose_lags T q v pos).mp eq
    exact ⟨lo,n+1,rfl⟩
  · rintro ⟨lo,n,rfl⟩ t ht
    exact repeat_eq ((turns_iff T).mpr lo) t ht n

private theorem coords {a b : State} {v : Cell} (h : a.observe = translate v 1 b.observe) :
    a.cell = shift v 1 b.cell := congrArg Reading.cell h

private theorem repeat_observe {w : Word} {d : Cell} {p T : Nat}
    (h : Translation.Events w d p T) (t : Nat) (ht : T ≤ t) (n : Nat) :
    (orbit w (t+p*n)).observe = translate d n (orbit w t).observe := by
  induction n with
  | zero => simp [translate]
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]
    simp [translate,next_shift]

theorem event_lags (T q : Nat) (v : Cell) (pos : 0 < q) :
    Translation.Events band.word v q T ↔ 233 ≤ T ∧ Allowed q v := by
  constructor
  · intro h
    have path : Translation.Positions band.word v q T := fun t ht => coords (h t ht)
    exact ⟨(any_event_iff (by decide) events_iff T).mp ⟨q,v,pos,h⟩,multiples pos path⟩
  · rintro ⟨lo,n,rfl,rfl⟩ t ht
    exact (repeat_observe ((events_iff T).mpr lo) t ht (n+1)).trans
      (by simp [translate,shift]; omega)

end Verified.LLLLLLRRRRLRL
end AtlasFrontier
