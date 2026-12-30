module

public import TurmiteInterop.Speed

@[expose] public section

/-! A downstream use of the McNamara–Boersma speed theorem via TurmiteLean Interop.
The position at time T is included. No uniformity over starting states is claimed. -/

namespace RecordRadius
open TurmiteInterop

/-- Largest absolute coordinate at any time from 0 through T. -/
def radius (w : Word) (s : State) : Nat → Nat
  | 0 => max (pos w s 0).1.natAbs (pos w s 0).2.natAbs
  | t + 1 => max (radius w s t)
      (max (pos w s (t+1)).1.natAbs (pos w s (t+1)).2.natAbs)

/-- Any exclusion of a positional highway on a valid, finitely painted start
gives sublinear growth of the running maximum in the fixed coordinate frame. -/
theorem sublinear_record {w : Word} {s : State} (ok : Valid w s)
    (paint : Painted s) (no : ¬ Highway w s) :
    ∀ C : Nat, ∃ N : Nat, ∀ T : Nat, N ≤ T → C * radius w s T ≤ T := by
  intro C
  obtain ⟨S, slow⟩ := sublinear_of_no_highway ok paint no C
  have scale (a b : Nat) : C * max a b = max (C * a) (C * b) := by
    rcases Nat.le_total a b with h | h
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left C h)]
    · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left C h)]
  have upto : ∀ t : Nat, S ≤ t →
      C * radius w s t ≤ max (C * radius w s S) t := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => exact Nat.le_max_left _ _
    | succ k ih =>
      obtain ⟨hx, hy⟩ := slow (S+k+1) (by omega)
      rw [← Nat.add_assoc, radius, scale, scale]
      omega
  refine ⟨max S (C * radius w s S), fun T hT => ?_⟩
  have h := upto T (by omega)
  omega

#print axioms sublinear_record
end RecordRadius
