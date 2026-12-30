module

public import Corner.Gap

@[expose] public section


/-! Transport a later translation back to the beginning of a known tail
and iterate a period for headings, turns and full observations. -/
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

theorem repeat_eq {α : Type} {f : Nat → α} {T p : Nat}
    (h : ∀ t, T ≤ t → f (t+p) = f t) (t : Nat) (ht : T ≤ t) (n : Nat) :
    f (t+p*n) = f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

theorem repeat_observe {w : Word} {d : Cell} {p T : Nat}
    (h : Translation.Events w d p T) (t : Nat) (ht : T ≤ t) (n : Nat) :
    (orbit w (t+p*n)).observe = translate d n (orbit w t).observe := by
  induction n with
  | zero => simp [translate]
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]
    simp [translate,next_shift]

end AtlasFrontier
