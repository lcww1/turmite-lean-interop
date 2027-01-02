module

public import TurmiteInterop.Onset

/-! Merlin's signed turn obstruction to a proper power. A pose cut fixes the
block's endpoints. No finite support or injectivity of the turn table is needed. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Onset
open Itinerary

def weight : Rotor → Int
  | .right => 1
  | .left => -1

def total (w : Word) (s : State) (N : Nat) : Nat → Int
  | 0 => 0
  | n+1 => total w s N n + weight (letter w (old w s (N+n)))

def winding (w : Word) (s : State) (N p : Nat) : Int := total w s N p / 4

def content (p : Nat) (v : Cell) (W : Int) : Nat :=
  Nat.gcd (Nat.gcd (Nat.gcd p v.1.natAbs) v.2.natAbs) W.natAbs

variable {w : Word} {s : State} {N p q : Nat} {v : Cell}

private theorem quarter (h : Side) (a : Rotor) :
    ((heading (Parity.turn a h)).val : Int) % 4 =
      ((heading h).val + weight a) % 4 := by
  cases h <;> cases a <;> decide

theorem closed_total (h : dir w s (N+p) = dir w s N) :
    total w s N p = winding w s N p * 4 := by
  have angle (n : Nat) : ((heading (dir w s (N+n))).val : Int) % 4 =
      ((heading (dir w s N)).val + total w s N n) % 4 := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, ← Nat.add_assoc, next_dir, quarter, ← Int.add_assoc,
        ← Int.emod_add_emod, ih, Int.emod_add_emod]
  have e := angle p
  rw [h] at e
  unfold winding
  omega

private theorem total_add (w : Word) (s : State) (N p q : Nat) :
    total w s N (p+q) = total w s N p + total w s (N+p) q := by
  induction q with
  | zero => simp [total]
  | succ q ih => rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc, Int.add_assoc]

private theorem total_copies (h : Turns w s N q) (d : Nat) :
    total w s N (q*d) = (d:Int) * total w s N q := by
  have move (n : Nat) : total w s (N+q) n = total w s N n := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [total, total, ih, show N+q+i = N+i+q by omega, h _ (by omega)]
  induction d with
  | zero => simp [total]
  | succ d ih =>
    rw [Nat.mul_succ, Nat.add_comm, total_add, move, ih, Int.natCast_succ,
      Int.add_mul, Int.one_mul, Int.add_comm]

theorem winding_copies (h : Poses w s N q v) (d : Nat) :
    winding w s N (q*d) = (d:Int) * winding w s N q := by
  change total w s N (q*d) / 4 = _
  rw [total_copies (turns_of_pose h), closed_total (h N (Nat.le_refl _)).2,
    ← Int.mul_assoc, Int.mul_ediv_cancel _ (by decide)]

/-- In particular, the shorter heading period holds at the supplied pose cut,
even if its original position certificate started much later. -/
theorem factors (ok : Valid w s) (hp : 0 < p) (hv : v ≠ (0,0))
    (a : Poses w s N p v) :
    ∃ q u d, LeastLag (PosPeriod w s) q ∧ 0 < d ∧ p = q*d ∧ v = scale u d ∧
      winding w s N p = (d:Int) * winding w s N q := by
  have tr : Translates w s N p v := fun i hi => (a i hi).1
  obtain ⟨h⟩ := plan_exists ok ⟨N,p,v,hp,hv,tr⟩
  obtain ⟨d,hd,period,drift⟩ := h.multiples hp tr
  exact ⟨h.p,h.v,d,⟨⟨h.positive,h.v,h.moves,h.N,h.tr⟩,h.minimal⟩,hd,period,drift,
    by rw [period]; exact winding_copies (pullback_pose hp a (pose_of_position h.tr)) d⟩

theorem least_of_winding (ok : Valid w s) (hp : 0 < p) (hv : v ≠ (0,0))
    (a : Poses w s N p v) (test : content p v (winding w s N p) = 1) :
    LeastLag (PosPeriod w s) p := by
  obtain ⟨q,u,d,least,_,period,drift,wind⟩ := factors ok hp hv a
  have divides (x : Int) : d ∣ ((d:Int) * x).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.dvd_mul_right _ _
  have one : d = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← test, content, wind, period, drift]
    exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_mul_left d q)
      (divides u.1)) (divides u.2)) (divides _)
  rwa [period, one, Nat.mul_one]

theorem least_observed {n : Nat} (len : w.turns.length = n+1) (ok : Valid w s)
    (paint : Painted s) (hp : 0 < p) (hv : v ≠ (0,0)) (a : Poses w s N p v)
    (test : content p v (winding w s N p) = 1) :
    LeastLag (ObsPeriod (machine w n) (encode s n)) p :=
  (least_period_iff len ok paint p).mp (least_of_winding ok hp hv a test)

end TurmiteInterop.Onset
