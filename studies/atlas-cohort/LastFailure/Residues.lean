import LastFailure.Forward

/-! A quantitative restriction on the occupied residue classes of a line.
A missing residue denotes agreement at every later start. -/
namespace AtlasFrontier.LastFailure.Clash.Span
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {A p m a b c e l r x y : Nat} {v d z : Cell}

private theorem cap (t W : Nat) (hp : 0 < p)
    (pos : 0 < t%(p*m)) (bound : t%(p*m)+W ≤ p*m) :
    ((t-1)/p)%m + ((t-1)%p+W)/p < m := by
  have pred : (t-1)%(p*m) = t%(p*m)-1 := by
    have eq := Nat.mod_add_div t (p*m)
    have ht := Nat.mod_lt t (show 0 < p*m by omega)
    rw [show t-1=t%(p*m)-1+p*m*(t/(p*m)) by omega,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  let u := (t-1)%(p*m)
  have less : (u+W)/p < m := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.mul_comm]
    unfold u
    omega)
  have eq : u+W = (u%p+W)+p*(u/p) := by
    have := Nat.mod_add_div u p
    omega
  rw [eq,Nat.add_mul_div_left _ _ hp] at less
  unfold u at less
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p m)] at less
  exact Nat.add_comm _ _ ▸ less

/-- Starting at a known site, every further disagreement on this line
must satisfy the same bound. Reduce the time of its first move minus
one modulo the test lag, then divide by the positional period. -/
theorem restriction (h : Span w A (p*m) v z a b l r) (yes : Good w A (p*m) v)
    (tr : Translation.Positions w d p A) (n : Nat)
    (hit : Span w A (p*m) v (shift d n z) c e x y) :
    ((a-A-1)/p+n)%m + ((a-A-1)%p+(b-a))/p < m := by
  obtain ⟨rfl,rfl⟩ := aligned yes tr n h hit
  have hp := Nat.pos_of_mul_pos_right yes.choose_spec.positive
  obtain ⟨pos,bound⟩ := hit.fits yes
  have law := cap _ _ hp pos bound
  have ha := h.later
  rw [show a+p*n-A-1 = a-A-1+p*n by omega,Nat.add_mul_div_left _ _ hp,
      Nat.add_mul_mod_self_left,Nat.add_sub_add_right] at law
  exact law

/-- The complementary classes give equality on the entire infinite tail. -/
theorem excluded (h : Span w A (p*m) v z a b l r) (yes : Good w A (p*m) v)
    (tr : Translation.Positions w d p A) (n : Nat)
    (no : m ≤ ((a-A-1)/p+n)%m + ((a-A-1)%p+(b-a))/p)
    (S : Nat) (late : A ≤ S) :
    (orbit w (S+p*m)).symbols (shift v 1 (shift d n z)) = (orbit w S).symbols (shift d n z) := by
  apply agreement yes.choose_spec.readings _ S late
  apply Classical.byContradiction
  intro ne
  have ha := h.later
  have hb := h.nonempty
  have loss := (h.predict yes tr n (a+p*n) (by omega) 0
    ((orbit w A).symbols (shift d n z))
    ((orbit w (A+p*m)).symbols (shift v 1 (shift d n z)))).mpr
      ⟨Ne.symm ne,by omega,by omega,rfl,rfl⟩
  obtain ⟨c,e,hit⟩ := span yes (by omega) loss
  exact (Nat.not_lt.mpr no) (h.restriction yes tr n hit)

/-- The two ordered pairs of digits share one endpoint when the
second site lies one full test displacement beyond the first. At the
same start, its copy index goes up by one. -/
theorem linked {q : Nat} (h : Span w A q v z a b l r) (yes : Good w A q v)
    (next : Span w A q v (shift v 1 z) c e x y) :
    r = x ∧ c = a+q ∧ e = b+q ∧ ∀ S, A ≤ S → ∀ j,
      (Clash w S q v j z l r ↔ Clash w S q v (j+1) (shift v 1 z) x y) := by
  have obs := yes.choose_spec.readings
  have tr : Translation.Positions w v q A := fun s g => congrArg Reading.cell (obs s g)
  obtain ⟨left,right⟩ := aligned yes tr 1 h next
  rw [Nat.mul_one] at left right
  have ha := h.later
  have early := (h.zero a (by omega)).mpr ⟨Nat.le_refl _,h.nonempty⟩
  have later := (next.zero (a+q) (by omega)).mpr ⟨by omega,by have := next.nonempty; omega⟩
  refine ⟨early.2.2.1.symm.trans later.2.1,left,right,?_⟩
  intro S late j
  rw [h.occurs S late,next.occurs S late,Nat.mul_succ]
  omega

end AtlasFrontier.LastFailure.Clash.Span
