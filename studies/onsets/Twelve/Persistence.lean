module

public import Eleven.Rectangle

@[expose] public section


/-! A phase mismatch hidden from a translating sequence of readings persists.
This can rule out whole intervals of candidate rectangular certificates. -/

namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

variable {w : Word} {v z : Cell} {T t p : Nat} {W : Panel}

/-- Convert an arbitrary masked entrance to the one-period relation at *every*
later time, even across block boundaries. -/
theorem readings_of_entrance {b : Zone} {a : Packed}
    (cont : ∀ s, b.Entry a s → b.Tail p s)
    (entry : b.Entry a (orbit b.word T)) (t : Nat) (ht : T ≤ t) :
    (orbit b.word (t+p)).observe = translate b.drift 1 (orbit b.word t).observe := by
  let j := (t-T)%p
  let k := (t-T)/p
  have hj : j < p := Nat.mod_lt _ (cont _ entry).1
  have h (i : Nat) : (orbit b.word (T+(p*i+j))).observe =
      translate b.drift i (orbit b.word (T+j)).observe := by
    simpa only [Nat.add_assoc] using Zone.fromBlank cont entry i j hj
  have decomp : t = T+(p*k+j) := by
    have := Nat.mod_add_div (t-T) p
    unfold j k
    omega
  rw [decomp,show T+(p*k+j)+p = T+(p*(k+1)+j) by rw [Nat.mul_succ];omega,h,h]
  simp [translate,next_shift]

/-- Neither copy can write a mismatched pair. If either did, the translated
positions would force a simultaneous visit, contradicting equality of reads. -/
theorem conflict_persists
    (events : ∀ i, T ≤ i → (orbit w (i+p)).observe = translate v 1 (orbit w i).observe)
    (bad : (orbit w (T+p)).symbols (shift v 1 z) ≠ (orbit w T).symbols z)
    (ht : T ≤ t) :
    (orbit w (t+p)).symbols (shift v 1 z) ≠ (orbit w t).symbols z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => exact bad
  | succ n ih =>
    have h := events (T+n) (by omega)
    have cell : (orbit w (T+n+p)).cell = shift v 1 (orbit w (T+n)).cell :=
      congrArg Reading.cell h
    have read : (orbit w (T+n+p)).read = (orbit w (T+n)).read :=
      congrArg Reading.symbol h
    have ne : z ≠ (orbit w (T+n)).cell := by
      intro e
      apply ih
      rw [e,← cell]
      exact read
    have ne' : shift v 1 z ≠ (orbit w (T+n+p)).cell := by
      rw [cell]
      simpa [shift,Prod.ext_iff] using ne
    rw [Nat.add_succ,Nat.succ_add,orbit,orbit,step,step]
    simpa only [ne,ne',ite_false] using ih

/-- A fixed conflict obstructs any later rectangle whose forward translates
cover the cell. This also applies when the next copy lies outside the box. -/
theorem Rectangle.excludes_conflict
    (events : ∀ i, T ≤ i → (orbit w (i+p)).observe = translate v 1 (orbit w i).observe)
    (bad : (orbit w (T+p)).symbols (shift v 1 z) ≠ (orbit w T).symbols z)
    (ht : T ≤ t) (r : Rectangle w t p v W) :
    ∀ x k, z = shift v k x → ¬ W.Inside x := by
  intro x k hx hin
  apply conflict_persists events bad ht
  simpa using (r.propagate_all 1 0 (by omega)).field z ⟨x,k,hin,hx⟩

theorem Rectangle.contains_time {i : Nat} (r : Rectangle w t p v W)
    (lo : t ≤ i) (hi : i < t+p) : W.Inside (orbit w i).cell := by
  simpa [Nat.add_sub_of_le lo] using r.inside (i-t) (by omega)

end AtlasFrontier
