import LastFailure.Intervals

/-! The disagreement intervals for different physical sites on one
drift line are translates. Time is measured in moves, without reducing
modulo the tested lag. The two pairs of digits need not be the same. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {A S U p q k j : Nat} {d v z : Cell} {l r : Nat}

/-- Slide a fixed-length hull along any positional translation. The
displacement used for the copies can be different from that translation. -/
theorem InCopy.slide (tr : Translation.Positions w d p S) (hp : 0 < q)
    (v : Cell) (n j : Nat) (z : Cell) :
    InCopy w S q v j z ↔ InCopy w (S+p*n) q v j (shift d n z) := by
  have step (i : Nat) : (orbit w (S+p*n+i)).cell =
      shift d n (orbit w (S+i)).cell := by
    rw [Nat.add_right_comm]
    exact iterated_drift (f := fun t => (orbit w t).cell) tr _ (by omega) n
  constructor
  · rintro ⟨B,h,x,hx,rfl⟩
    obtain ⟨C,c⟩ := hull_exists w (S+p*n) hp
    refine ⟨C,c,shift d n x,?_,?_⟩
    · apply h.minimal (fun y => C.Inside (shift d n y)) _ _ _ hx
      · intro a b c d u ha hb hc hd hu
        simp only [Between,Panel.Inside,shift] at *
        omega
      · intro i hi
        rw [← step]
        exact c.cover i hi
    · apply Prod.ext <;> simp only [shift] <;> omega
  · rintro ⟨C,c,x,hx,e⟩
    obtain ⟨B,h⟩ := hull_exists w S hp
    refine ⟨B,h,back d n x,?_,?_⟩
    · apply c.minimal (fun y => B.Inside (back d n y)) _ _ _ hx
      · intro a b c d u ha hb hc hd hu
        simp only [Between,Panel.Inside,back] at *
        omega
      · intro i hi
        rw [step,back_shift]
        exact h.cover i hi
    · simp only [Prod.ext_iff,shift,back] at *
      omega

namespace Clash

/-- The copy-zero interval [lo,stop) is a clock for every copy. A first
pass at A fixes which portion of the history is being described. -/
structure Span (w : Word) (A q : Nat) (v z : Cell) (lo stop l r : Nat) : Prop where
  later : A < lo
  nonempty : lo < stop
  occurs : ∀ S, A ≤ S → ∀ j x y, Clash w S q v j z x y ↔
    lo ≤ S + q*j ∧ S + q*j < stop ∧ x = l ∧ y = r

theorem span (yes : Good w A q v) (lo : A ≤ S) (bad : Clash w S q v k z l r) :
    ∃ a b, Span w A q v z a b l r := by
  rcases classify yes z with never|⟨u,v',depth,x,y,hu,uv,vq,_,rep⟩
  · exact (never S lo k l r bad).elim
  have hp := yes.choose_spec.positive
  have form (T : Nat) (h : A ≤ T) (j a b : Nat) :
      Clash w T q v j z a b ↔
        A+u+q*depth ≤ T+q*j ∧ T+q*j < A+v'+q*depth ∧ a = x ∧ b = y := by
    let i := (T-A)%q
    let n := (T-A)/q
    have hi : i < q := Nat.mod_lt _ hp
    have e : T = A+i+q*n := by
      have := Nat.mod_add_div (T-A) q
      unfold i n
      omega
    rw [e,rep i hi n j a b]
    have total : A+i+q*n+q*j = A+i+q*(n+j) := by rw [Nat.mul_add]; omega
    rw [total]
    by_cases same : n+j=depth
    · rw [same]; omega
    rcases Nat.lt_or_gt_of_ne same with small|big
    · have bound := Nat.mul_le_mul_left q (show n+j+1 ≤ depth by omega)
      rw [Nat.mul_succ] at bound
      omega
    · have bound := Nat.mul_le_mul_left q (show depth+1 ≤ n+j by omega)
      rw [Nat.mul_succ] at bound
      omega
  obtain ⟨_,_,rfl,rfl⟩ := (form S lo k l r).mp bad
  exact ⟨_,_,⟨by omega,by omega,form⟩⟩

variable {a b c e l' r' : Nat}

theorem Span.zero (h : Span w A q v z a b l r) (t : Nat) (ht : A ≤ t) :
    Clash w t q v 0 z l r ↔ a ≤ t ∧ t < b := by
  simpa using h.occurs t ht 0 l r

/-- Once a discrepancy has been seen, membership suffices. -/
theorem Span.membership (h : Span w A q v z a b l r) (yes : Good w A q v)
    (t : Nat) (ht : A ≤ t) (j : Nat) :
    InCopy w t q v j z ↔ a ≤ t+q*j ∧ t+q*j < b := by
  have ha := h.later
  have witness := (h.zero a (by omega)).mpr ⟨Nat.le_refl _,h.nonempty⟩
  obtain ⟨_,h₁,h₂,ne⟩ := witness
  have tr := yes.choose_spec.readings
  have diff : (orbit w (A+q)).symbols (shift v 1 z) ≠ (orbit w A).symbols z := by
    intro eq
    exact ne (h₁.symm.trans ((agreement tr eq a (by omega)).symm.trans h₂))
  obtain ⟨u,v'⟩ := frozen tr diff ht
  obtain ⟨u',v''⟩ := frozen tr diff (show A ≤ a by omega)
  constructor
  · intro mem
    have z' := (h.occurs t ht j l r).mp
      ⟨mem,u.trans (u'.symm.trans h₁),v'.trans (v''.symm.trans h₂),ne⟩
    exact ⟨z'.1,z'.2.1⟩
  · rintro ⟨u,v'⟩
    exact ((h.occurs t ht j l r).mpr ⟨u,v',rfl,rfl⟩).1

/-- Two sites separated by n positional drifts have equal interval
lengths. Both absolute copy-zero endpoints move by exactly n periods.
No relation between the two ordered digit pairs is assumed. -/
theorem Span.aligned (yes : Good w A q v) (tr : Translation.Positions w d p A)
    (n : Nat) (h : Span w A q v z a b l r)
    (h' : Span w A q v (shift d n z) c e l' r') :
    c = a+p*n ∧ e = b+p*n := by
  have law (t : Nat) (ht : A ≤ t) :
      (a ≤ t ∧ t < b) ↔ (c ≤ t+p*n ∧ t+p*n < e) := by
    have m := InCopy.slide (S:=t) (fun s hs => tr s (by omega))
      yes.choose_spec.positive v n 0 z
    rw [h.membership yes t ht,h'.membership yes _ (by omega)] at m
    simpa using m
  have ha := h.later
  have ab := h.nonempty
  have := law a (by omega)
  have prior := law (a-1) (by omega)
  have final := law (b-1) (by omega)
  have next := law b (by omega)
  omega

end Clash
end AtlasFrontier.LastFailure
