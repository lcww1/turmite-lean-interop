import LastFailure.Discrepancy

/-! A fixed physical disagreement cannot occur in two different copies
at the same start after a first pass. This applies to arbitrary drift,
including axis-parallel drift. The tight rectangles can still overlap. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxHeartbeats 1000000
attribute [local irreducible] orbit
variable {w : Word} {A S t U q j k : Nat} {v z : Cell} {l r : Nat}

namespace InCopy

private theorem earlier (tr : Translation.Positions w v q S) (hp : 0 < q)
    (P : Cell → Prop) (stable : ∀ a, P (shift v 1 a) → P a)
    (lo : S ≤ t) (h : ∀ i, i < q → P (orbit w (t+i)).cell) :
    ∀ i, i < q → P (orbit w (S+i)).cell := by
  induction lo with
  | refl => exact h
  | @step n hn ih =>
    apply ih
    intro i hi
    cases i with
    | zero =>
      have h' := h (q-1) (by omega)
      rw [show n.succ+(q-1)=n+q by omega,tr n hn] at h'
      exact stable _ h'
    | succ i =>
      rw [show n+i.succ=n.succ+i by omega]
      exact h i (by omega)

private theorem later (tr : Translation.Positions w v q t)
    (P : Cell → Prop) (stable : ∀ a, P a → P (shift v 1 a))
    (hi : t ≤ U) (h : ∀ i, i < q → P (orbit w (t+i)).cell) :
    ∀ i, i < q → P (orbit w (U+i)).cell := by
  induction hi with
  | refl => exact h
  | @step n hn ih =>
    intro i hi
    by_cases last : i+1=q
    · rw [show n.succ+i=n+q by omega,tr n hn]
      exact stable _ (ih 0 (by omega))
    rw [show n.succ+i=n+(i+1) by omega]
    exact ih _ (by omega)

/-- A fixed site belongs to the same indexed box on an interval of
starts. For each coordinate the two ends move in the drift direction. -/
theorem convex (tr : Translation.Positions w v q S) (hp : 0 < q)
    (lo : S ≤ t) (hi : t ≤ U) (a : InCopy w S q v j z) (b : InCopy w U q v j z) :
    InCopy w t q v j z := by
  obtain ⟨B,h⟩ := hull_exists w t hp
  obtain ⟨E,e,x,hx,rfl⟩ := a
  obtain ⟨F,f,y,hy,eq⟩ := b
  have : y=x := by simpa using congrArg (back v j) eq
  subst y
  let L := fun u : Cell =>
    (0 ≤ v.1 → u.1 < B.west+B.width) ∧ (v.1 ≤ 0 → B.west ≤ u.1) ∧
    (0 ≤ v.2 → u.2 < B.south+B.height) ∧ (v.2 ≤ 0 → B.south ≤ u.2)
  let R := fun u : Cell =>
    (0 ≤ v.1 → B.west ≤ u.1) ∧ (v.1 ≤ 0 → u.1 < B.west+B.width) ∧
    (0 ≤ v.2 → B.south ≤ u.2) ∧ (v.2 ≤ 0 → u.2 < B.south+B.height)
  have left : L x := by
    apply e.minimal L _ _ x hx
    · intro a b c d u ha hb hc hd hu
      simp only [Between,L] at *
      omega
    refine earlier tr hp L ?back lo ?_
    case back =>
      intro a ha
      simp only [L,shift,Int.natCast_one,Int.one_mul] at ha ⊢
      omega
    · intro i hi
      have := h.cover i hi
      unfold Panel.Inside at this
      unfold L
      omega
  have right : R x := by
    apply f.minimal R _ _ x hy
    · intro a b c d u ha hb hc hd hu
      simp only [Between,R] at *
      omega
    refine later (v:=v) (fun n hn => tr n (by omega)) R ?front hi ?_
    case front =>
      intro a ha
      simp only [R,shift,Int.natCast_one,Int.one_mul] at ha ⊢
      omega
    · intro i hi
      have := h.cover i hi
      unfold Panel.Inside at this
      unfold R
      omega
  exact ⟨B,h,x,by unfold L at left;unfold R at right;unfold Panel.Inside;omega,rfl⟩

end InCopy

namespace Clash

/-- The digits at the second endpoint do not need to be specified. -/
theorem convex (tr : Translation.Events w v q S) (hp : 0 < q)
    (lo : S ≤ t) (hi : t ≤ U) (a : Clash w S q v j z l r) (b : InCopy w U q v j z) :
    Clash w t q v j z l r := by
  obtain ⟨mem,rfl,rfl,bad⟩ := a
  obtain ⟨x,y⟩ := frozen tr (Ne.symm bad) lo
  exact ⟨InCopy.convex (fun n hn => congrArg Reading.cell (tr n hn)) hp lo hi mem b,x,y,bad⟩

private theorem clear (yes : Good w A q v) (n : Nat) :
    ∀ i x a b, ¬ Clash w (A+q*n) q v i x a b := by
  obtain ⟨B,h⟩ := yes
  intro i x a b bad
  exact (free h.readings h.positive h.moves).mp ⟨B,h⟩ _ x a b
    ((transfer h.readings h.positive n i x a b).mpr bad)

/-- A successful residue occurs in every block of q consecutive starts
after the first pass. No one site can stay in a failing copy that long. -/
theorem short (yes : Good w A q v) (lo : A ≤ S) (_order : S ≤ U)
    (a : Clash w S q v j z l r) (b : InCopy w U q v j z) :
    U+1 < S+q := by
  have hp := yes.choose_spec.positive
  have tr : Translation.Events w v q S := fun t ht => yes.choose_spec.readings t (by omega)
  have div := Nat.mod_add_div (S-A) q
  have lt := Nat.mod_lt (S-A) hp
  apply Classical.byContradiction
  intro long
  by_cases eq : (S-A)%q = 0
  · apply clear yes ((S-A)/q) j z l r
    rw [show A+q*((S-A)/q)=S by omega]
    exact a
  apply clear yes ((S-A)/q+1) j z l r
  rw [Nat.mul_add,Nat.mul_one]
  exact convex tr hp (by omega) (by omega) a b

/-- After a pass, two occurrences of the same physical disagreement,
even at different starts, are less than a lag apart in copy zero
after transferring them there. -/
theorem distance (yes : Good w A q v) (lo : A ≤ S) (late : A ≤ U)
    (a : Clash w S q v j z l r) (b : InCopy w U q v k z) :
    U+q*k+1 < S+q*j+q := by
  have hp := yes.choose_spec.positive
  have tr : Translation.Events w v q S := fun t ht => yes.choose_spec.readings t (by omega)
  have tr' : Translation.Positions w v q U :=
    fun t ht => congrArg Reading.cell (yes.choose_spec.readings t (by omega))
  by_cases order : S+q*j ≤ U+q*k
  · exact short yes (by omega) order ((transfer tr hp j 0 z l r).mp a)
      ((InCopy.transfer tr' hp k 0 z).mp b)
  omega

/-- The boxes can overlap. Once a lag has worked, an unequal physical
comparison can never lie in two of its copies at the same start. -/
theorem single_copy (yes : Good w A q v) (lo : A ≤ S)
    (a : Clash w S q v j z l r) (b : InCopy w S q v k z) : j = k := by
  have f := distance yes lo lo a b
  have g := distance yes lo lo (j:=k) (l:=l) (r:=r) ⟨b,a.2⟩ a.1
  have mono (n m : Nat) (lt : n < m) : q*n+q ≤ q*m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left q lt
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt => by have := mono k j lt;omega))
    (Nat.le_of_not_lt (fun lt => by have := mono j k lt;omega))

/-- Between two interruptions at a fixed lag, a repeated disagreement
at the same physical site must move to a strictly smaller copy index. -/
theorem decreases (tr : Translation.Events w v q S)
    (lo : S ≤ t) (hi : t ≤ U) (yes : Good w t q v)
    (a : Clash w S q v j z l r) (b : InCopy w U q v k z) : k < j := by
  have hp := yes.choose_spec.positive
  have tr' : Translation.Positions w v q U :=
    fun t ht => congrArg Reading.cell (tr t (by omega))
  apply Nat.lt_of_not_ge
  intro le
  have := Nat.mul_le_mul_left q le
  exact clear yes j 0 z l r (convex (fun t ht => tr t (by omega)) hp (by omega) (by omega)
    ((transfer tr hp j 0 z l r).mp a) ((InCopy.transfer tr' hp k 0 z).mp b))

variable {s u : Nat}

private theorem no_higher (yes : Good w A q v) (hs : s < q)
    (a : Clash w (A+s) q v j z l r) (b : InCopy w (A+u) q v k z) : k ≤ j := by
  have hp := yes.choose_spec.positive
  have tr : Translation.Events w v q (A+s) := fun t ht => yes.choose_spec.readings t (by omega)
  have tr' : Translation.Positions w v q (A+u) :=
    fun t ht => congrArg Reading.cell (yes.choose_spec.readings t (by omega))
  apply Nat.le_of_not_lt
  intro gt
  have bound := Nat.mul_le_mul_left q (show j+1 ≤ k from gt)
  rw [Nat.mul_succ] at bound
  apply clear yes (j+1) 0 z l r
  rw [Nat.mul_succ]
  exact convex (fun t ht => tr t (by omega)) hp (by omega) (by omega)
    ((transfer tr hp j 0 z l r).mp a) ((InCopy.transfer tr' hp k 0 z).mp b)

/-- The index is constant throughout the entire first cycle wherever
this physical site disagrees. The ordered digits are constant too. -/
theorem first_cycle {x y : Nat} (yes : Good w A q v) (hs : s < q) (hu : u < q)
    (a : Clash w (A+s) q v j z l r) (b : Clash w (A+u) q v k z x y) :
    k = j ∧ x = l ∧ y = r := by
  obtain rfl := Nat.le_antisymm (no_higher yes hs a b.1) (no_higher yes hu b a.1)
  refine ⟨rfl,?_⟩
  have hp := yes.choose_spec.positive
  by_cases le : s ≤ u
  · have c := convex (fun t ht => yes.choose_spec.readings t (by omega)) hp
      (by omega) (Nat.le_refl _) a b.1
    exact ⟨b.2.1.symm.trans c.2.1,b.2.2.1.symm.trans c.2.2.1⟩
  have c := convex (fun t ht => yes.choose_spec.readings t (by omega)) hp
    (by omega) (Nat.le_refl _) b a.1
  exact ⟨c.2.1.symm.trans a.2.1,c.2.2.1.symm.trans a.2.2.1⟩

private theorem endpoints (P : Nat → Prop) (n : Nat)
    (nonempty : ∃ i, i < n ∧ P i) :
    ∃ a b, P a ∧ P b ∧ b < n ∧ ∀ i, i < n → P i → a ≤ i ∧ i ≤ b := by
  induction n with
  | zero => obtain ⟨_,h,_⟩ := nonempty;omega
  | succ n ih =>
    by_cases earlier : ∃ i, i < n ∧ P i
    · obtain ⟨a,b,x,y,h,limits⟩ := ih earlier
      by_cases last : P n
      · refine ⟨a,n,x,last,by omega,?_⟩
        intro i hi pi
        by_cases eq : i=n
        · have := limits b h y
          omega
        have := limits i (by omega) pi
        omega
      refine ⟨a,b,x,y,by omega,?_⟩
      intro i hi pi
      have : i ≠ n := fun eq => last (eq ▸ pi)
      exact limits i (by omega) pi
    obtain ⟨i,hi,pi⟩ := nonempty
    have eq : ∀ j, j < n+1 → P j → j = n := by
      intro j hj pj
      have : ¬ j < n := fun h => earlier ⟨j,h,pj⟩
      omega
    have := eq i hi pi
    refine ⟨i,i,pi,pi,hi,?_⟩
    intro j hj pj
    have := eq j hj pj
    omega

/-- Single-site normal form. Starting at any passing time A, one
disagreement in the first cycle fixes a nonempty interval of residues.
The same interval recurs exactly j+1 times, in copies j down to zero.
Neither a least period nor a diagonal assumption is required. -/
theorem runs (yes : Good w A q v) (hs : s < q)
    (a : Clash w (A+s) q v j z l r) :
    ∃ lo stop, 0 < lo ∧ lo ≤ s ∧ s < stop ∧ stop ≤ q ∧
      ∀ i, i < q → ∀ n k x y, Clash w (A+i+q*n) q v k z x y ↔
        lo ≤ i ∧ i < stop ∧ n+k = j ∧ x = l ∧ y = r := by
  have hp := yes.choose_spec.positive
  obtain ⟨lo,b,hlo,hb,hq,bounds⟩ := endpoints
    (fun i => Clash w (A+i) q v j z l r) q ⟨s,hs,a⟩
  have first : 0 < lo := by
    by_cases eq : lo=0
    · subst lo
      exact (clear yes 0 j z l r (by simpa using hlo)).elim
    omega
  have := bounds s hs a
  refine ⟨lo,b+1,first,by omega,by omega,by omega,?_⟩
  intro i hi n k x y
  rw [← transfer (fun t ht => yes.choose_spec.readings t (by omega)) hp n k]
  constructor
  · intro bad
    obtain ⟨eq,rfl,rfl⟩ := first_cycle yes hs hi a bad
    rw [eq] at bad
    have := bounds i hi bad
    omega
  rintro ⟨low,high,eq,rfl,rfl⟩
  rw [eq]
  exact convex (fun t ht => yes.choose_spec.readings t (by omega)) hp
    (by omega) (by omega) hlo hb.1

/-- Complete classification at a physical site. Every later occurrence
pulls back to the first cycle. The count of copies that disagree in the
first cycle is at most one, even across different residues. -/
theorem classify (yes : Good w A q v) (z : Cell) :
    (∀ S, A ≤ S → ∀ k x y, ¬ Clash w S q v k z x y) ∨
      ∃ lo stop j l r, 0 < lo ∧ lo < stop ∧ stop ≤ q ∧ l ≠ r ∧
        ∀ i, i < q → ∀ n k x y, Clash w (A+i+q*n) q v k z x y ↔
          lo ≤ i ∧ i < stop ∧ n+k = j ∧ x = l ∧ y = r := by
  have hp := yes.choose_spec.positive
  by_cases present : ∃ S, A ≤ S ∧ ∃ k x y, Clash w S q v k z x y
  · obtain ⟨S,h,k,x,y,bad⟩ := present
    have hmod := Nat.mod_add_div (S-A) q
    have lt := Nat.mod_lt (S-A) hp
    rw [show S = A+(S-A)%q+q*((S-A)/q) by omega] at bad
    have witness := (transfer (fun t ht => yes.choose_spec.readings t (by omega))
      hp ((S-A)/q) k z x y).mpr bad
    obtain ⟨lo,stop,pos,left,right,bound,iff⟩ := runs yes lt witness
    exact Or.inr ⟨lo,stop,_,x,y,pos,by omega,bound,bad.2.2.2,iff⟩
  exact Or.inl (fun S h k x y a => present ⟨S,h,k,x,y,a⟩)

end Clash
end AtlasFrontier.LastFailure
