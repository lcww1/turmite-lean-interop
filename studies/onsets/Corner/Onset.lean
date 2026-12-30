module

public import Twelve.Persistence

@[expose] public section


/-! Earliest translation times for general sequences and cyclic ant walks.
No concrete highway or catalogue is needed. -/

namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 32000000

/-- A second translation would carry the last failure of the first one
into its own successful tail. The actions must commute and cancel. -/
theorem onset_bound {α : Type} (f : Nat → α) (a b : α → α)
    (cancel : Function.Injective b) (comm : ∀ x, a (b x) = b (a x))
    {p q T B : Nat} (pos : 0 < q)
    (exact_start : ∀ S, (∀ t, S ≤ t → f (t+p) = a (f t)) ↔ B ≤ S)
    (other : ∀ t, T ≤ t → f (t+q) = b (f t)) : B ≤ T := by
  by_cases early : T < B
  · have earlier := (exact_start (B-1)).mp (by
      intro t ht
      apply cancel
      rw [← other (t+p) (by omega), ← comm, ← other t (by omega),
          show t+p+q = t+q+p by omega]
      exact (exact_start B).mpr (Nat.le_refl B) _ (by omega))
    omega
  omega

theorem iterated_drift {f : Nat → Cell} {T p : Nat} {v : Cell}
    (h : ∀ t, T ≤ t → f (t+p) = shift v 1 (f t)) (t : Nat) (ht : T ≤ t) (k : Nat) :
    f (t+p*k) = shift v k (f t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih,next_shift]

/-- The turn is selected by the pre-write phase. -/
def relativeTurn (w : Word) (t : Nat) : Rotor :=
  (w.turns[(orbit w t).read]?).getD .left

/-- Vary the period and the action. Only the reference action needs to
commute with each candidate, and only the candidates need to cancel. -/
theorem any_lag_iff {α D : Type} (f : Nat → α) (act : D → α → α) {d : D}
    (cancel : ∀ v, Function.Injective (act v))
    (comm : ∀ v x, act d (act v x) = act v (act d x))
    {p B : Nat} (pos : 0 < p)
    (start : ∀ S, (∀ t, S ≤ t → f (t+p) = act d (f t)) ↔ B ≤ S) (T : Nat) :
    (∃ q v, 0 < q ∧ ∀ t, T ≤ t → f (t+q) = act v (f t)) ↔ B ≤ T := by
  constructor
  · rintro ⟨q,v,hq,h⟩
    exact onset_bound f _ _ (cancel v) (comm v) hq start h
  · exact fun h => ⟨p,d,pos,(start T).mpr h⟩

variable {w : Word} {B p : Nat} {d : Cell}

theorem any_position_iff (pos : 0 < p)
    (start : ∀ S, (∀ t, S ≤ t → (orbit w (t+p)).cell =
        shift d 1 (orbit w t).cell) ↔ B ≤ S) (T : Nat) :
    (∃ q v, 0 < q ∧ ∀ t, T ≤ t → (orbit w (t+q)).cell =
        shift v 1 (orbit w t).cell) ↔ B ≤ T := by
  refine any_lag_iff (fun t => (orbit w t).cell) (fun v => shift v 1) (d := d) ?_ ?_ pos start T
  · intro v x y h
    simpa [shift,Prod.ext_iff] using h
  · intro v x
    simp [shift] <;> omega

theorem any_pose_iff (pos : 0 < p)
    (start : ∀ S, (∀ t, S ≤ t → (orbit w (t+p)).cell = shift d 1 (orbit w t).cell ∧
      (orbit w (t+p)).heading = (orbit w t).heading) ↔ B ≤ S) (T : Nat) :
    (∃ q v, 0 < q ∧ ∀ t, T ≤ t → (orbit w (t+q)).cell = shift v 1 (orbit w t).cell ∧
      (orbit w (t+q)).heading = (orbit w t).heading) ↔ B ≤ T := by
  let move := fun (v : Cell) (x : Cell × Side) => (shift v 1 x.1,x.2)
  have h := any_lag_iff (fun t => ((orbit w t).cell,(orbit w t).heading))
    move (d := d) (B := B)
    (by intro v x y e; simpa [move,shift,Prod.ext_iff] using e)
    (by intro v x; simp [move,shift] <;> omega) pos
    (by simpa only [move,Prod.mk.injEq] using start) T
  simpa only [move,Prod.mk.injEq] using h

theorem any_turn_iff (pos : 0 < p)
    (start : ∀ S, (∀ t, S ≤ t → relativeTurn w (t+p) = relativeTurn w t) ↔ B ≤ S) (T : Nat) :
    (∃ q, 0 < q ∧ ∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔ B ≤ T := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact onset_bound (relativeTurn w) id id (fun _ _ e => e) (fun _ => rfl) hq start h
  · exact fun h => ⟨p,pos,(start T).mpr h⟩

theorem any_event_iff (pos : 0 < p)
    (start : ∀ S, (∀ t, S ≤ t → (orbit w (t+p)).observe =
        translate d 1 (orbit w t).observe) ↔ B ≤ S) (T : Nat) :
    (∃ q v, 0 < q ∧ ∀ t, T ≤ t → (orbit w (t+q)).observe =
        translate v 1 (orbit w t).observe) ↔ B ≤ T := by
  refine any_lag_iff (fun t => (orbit w t).observe)
    (fun v => translate v 1) (d := d) ?_ ?_ pos start T
  · rintro v ⟨x,h,s⟩ ⟨y,g,r⟩ e
    simpa [translate,shift,Prod.ext_iff] using e
  · intro v x
    simp [translate,shift] <;> omega

end AtlasFrontier
