module

public import Power

@[expose] public section


namespace AtlasCohort
set_option autoImplicit false

/-- Test repetition only at proper divisors of the literal length. -/
def primitive (w : List TurmiteLean.Rotor) : Bool :=
  !(List.range w.length).any (fun d =>
    d != 0 && w.length % d == 0 &&
      (List.replicate (w.length / d) (w.take d)).flatten == w)

/-- Primitivity means absence of a decomposition into two or more copies. -/
theorem primitive_iff (w : TurmiteLean.Highways.Word) :
    primitive w.turns = true ↔
      ¬ ∃ b : TurmiteLean.Highways.Word, ∃ k, 2 ≤ k ∧
        TurmiteLean.Highways.Short.blocks b k = w.turns := by
  let pass := fun d : Nat => d != 0 && w.turns.length % d == 0 &&
    (List.replicate (w.turns.length / d) (w.turns.take d)).flatten == w.turns
  have test (d : Nat) : pass d = true ↔
      d ≠ 0 ∧ w.turns.length % d = 0 ∧
      (List.replicate (w.turns.length / d) (w.turns.take d)).flatten = w.turns := by
    simp [pass,and_assoc]
  change (!(List.range w.turns.length).any pass) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  apply not_congr
  constructor
  · rintro ⟨d,hd,h⟩
    have lt := List.mem_range.mp hd
    obtain ⟨pos,div,eq⟩ := (test d).mp h
    have len : (w.turns.take d).length = d := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
    refine ⟨⟨w.turns.take d,List.length_pos_iff.mp (by omega)⟩,w.turns.length/d,?_,eq⟩
    have dv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero div)
    by_cases z : w.turns.length / d = 0
    · rw [z,Nat.zero_mul] at dv; omega
    by_cases o : w.turns.length / d = 1
    · rw [o,Nat.one_mul] at dv; omega
    have positive := Nat.pos_of_ne_zero z
    omega
  · rintro ⟨b,k,big,eq⟩
    have pos := List.length_pos_iff.mpr b.nonempty
    have len : w.turns.length = k*b.turns.length := by
      rw [← eq,TurmiteLean.Highways.Short.length_blocks]
    have take : w.turns.take b.turns.length = b.turns := by
      rw [← eq]
      cases k with
      | zero => omega
      | succ k => simp [TurmiteLean.Highways.Short.blocks,List.replicate_succ]
    refine ⟨b.turns.length, List.mem_range.mpr ?_,(test _).mpr ⟨by omega,?_,?_⟩⟩
    · rw [len]
      have := Nat.mul_le_mul_right b.turns.length big
      omega
    · rw [len,Nat.mul_mod_left]
    · rw [len,Nat.mul_div_cancel _ pos,take]
      exact eq

end AtlasCohort
