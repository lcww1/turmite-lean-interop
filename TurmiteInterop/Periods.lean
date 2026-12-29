module

public import TurmiteInterop.Geometry

/-! The same positive positional lag and nonzero vector eventually recur in
the trace. The comparison uses the tape at two cuts, allowing later onset. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop

variable {w : Word} {s : State} {N p : Nat} {v : Cell}

theorem Repeats.translates (h : Repeats w s N p v) :
    Translates w s N p v := fun t ht => (h t ht).1

private theorem direction_unique {z : Cell} {a b : Side}
    (h : neighbour z a = neighbour z b) : a = b := by
  cases a <;> cases b <;> simp [neighbour] at h ⊢ <;> omega

/-- Compare one fixed pair of sites. A matched colour at the cut remains
matched because all later visits are paired and the update is site-local. -/
private theorem colour (tr : Translates w s N p v) (z : Cell)
    (start : ink w s (N+p) (shift v z) = ink w s N z)
    (t : Nat) (ht : N ≤ t) : ink w s (t+p) (shift v z) = ink w s t z := by
  induction ht with
  | refl => exact start
  | @step t ht ih =>
    rw [show t+1+p = t+p+1 by omega, next_ink, next_ink w s t, tr t ht]
    by_cases hit : z = pos w s t
    · subst z
      have same : old w s (t+p) = old w s t := by
        change ink w s (t+p) (pos w s (t+p)) = ink w s t (pos w s t)
        rw [tr t ht, ih]
      simp only [same, ite_true]
    · have miss : shift v z ≠ shift v (pos w s t) :=
        fun h => hit (shift_injective v h)
      rw [ite_eq_right miss, ite_eq_right hit, ih]

/-- Keep p and v verbatim. The output threshold can be later than N. -/
theorem same_period (paint : Painted s) (tr : Translates w s N p v)
    (hp : 0 < p) (hv : v ≠ (0,0)) : ∃ A, N ≤ A ∧ Repeats w s A p v := by
  obtain ⟨a,ha⟩ := painted_walk w paint N
  obtain ⟨b,hb⟩ := painted_walk w paint (N+p)
  obtain ⟨K,_,outside⟩ := avoids tr hp hv (a ++ b)
  refine ⟨max K (N+1), by omega, fun t ht => ⟨tr t (by omega), ?_, ?_⟩⟩
  · cases t with
    | zero => omega
    | succ j =>
      have e := tr (j+1) (by omega)
      rw [show j+1+p = j+p+1 by omega, next_pos, next_pos w s j, tr j (by omega),
          ← shift_neighbour] at e
      rw [show j+1+p = j+p+1 by omega]
      exact direction_unique e
  · change ink w s (t+p) (pos w s (t+p)) = ink w s t (pos w s t)
    rw [tr t (by omega)]
    apply colour tr _ _ _ (by omega)
    have h₁ : pos w s t ∉ a :=
      fun h => outside t (by omega) (List.mem_append.mpr (.inl h))
    have h₂ : shift v (pos w s t) ∉ b := by
      rw [← tr t (by omega)]
      exact fun h => outside (t+p) (by omega) (List.mem_append.mpr (.inr h))
    exact (hb _ h₂).trans (ha _ h₁).symm

/-- With finite paint, the two word-model period predicates agree at fixed lag and drift. -/
theorem period_iff (paint : Painted s) (hp : 0 < p) (hv : v ≠ (0,0)) :
    (∃ N, Translates w s N p v) ↔ ∃ A, Repeats w s A p v := by
  constructor
  · rintro ⟨N, tr⟩
    obtain ⟨A,_,h⟩ := same_period paint tr hp hv
    exact ⟨A,h⟩
  · rintro ⟨A,h⟩
    exact ⟨A,h.translates⟩

end TurmiteInterop
