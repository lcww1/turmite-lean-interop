import Loss1662.Families

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Waiting Common Survives)
variable {m i k T : Nat} {chosen : Nat → Prop} (c : Entry T)
include c

/-- The labels are eventually constant for erasure, even though a site
test was certified with the more conservative geometric bound 67. -/
theorem saturated (loss : Loss T i) (hm : 39 ≤ m) :
    Removes T i m ↔ ∀ z, Common T i z → phase T z = 0 := by
  obtain ⟨b,mem,h⟩ := (exactly c).mp loss
  have e : Removes T i m ↔ Removes T i 67 := by
    rw [single c mem h,single c mem h,Nat.min_eq_right hm]
    simp;omega
  obtain ⟨s,ms,a,l,_⟩ := on_strip mem h
  obtain ⟨v,g⟩ := validated ms
  obtain ⟨n,y,_⟩ := of_decide_eq_true l
  have f := facts g n
  have u : s.lo < 18688 := by
    simp only [Span.stable,Bool.and_eq_true,decide_eq_true_eq] at v
    omega
  rw [e,infinite c v a f n u y (by decide)]
  simp only [common c v a f n]

theorem sharp :
    (∀ i, Loss T i → ∀ m, k ≤ m → (Removes T i m ↔ Removes T i k)) ↔ 39 ≤ k := by
  constructor
  · intro h
    have a : (strips.head (by decide)).Has 3750 := by constructor <;> decide
    have mem := List.head_mem (l:=strips) (by decide)
    have w := h _ ((exactly c).mpr ⟨_,mem,a⟩)
    have r : Removes T 3750 38 := (single c mem a).mpr (by decide)
    have u : ¬ Removes T 3750 39 := by rw [single c mem a];decide
    exact Nat.lt_of_not_ge fun bad => u ((w 39 (by omega)).mpr ((w 38 bad).mp r))
  intro g i loss m le
  exact (saturated c loss (by omega : 39 ≤ m)).trans (saturated c loss g).symm

/-- From any erasing family extract either a singleton, or a pair in
which neither member alone erases the intersection. -/
theorem extract (only : ∀ m, chosen m → Waiting (T+i) m) (gone : Erased T i chosen) :
    (∃ m, chosen m ∧ Removes T i m) ∨
    ∃ m n, chosen m ∧ chosen n ∧ m ≠ n ∧ ¬ Removes T i m ∧ ¬ Removes T i n ∧
      ¬∃ z, Common T i z ∧ Hit T i m z ∧ Hit T i n z := by
  obtain ⟨b,mem,h,fire⟩ := (classify c only).mp gone
  rcases fire with ⟨m,g,j⟩|⟨⟨m,g,j⟩,⟨n,v,u⟩⟩
  · exact .inl ⟨m,g,(single c mem h).mpr ⟨(only _ g).1,j⟩⟩
  have k := legal mem
  simp only [Strip.legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at k
  obtain ⟨d,x⟩ := k.1.1.1.1.2 _ j
  have y := k.1.1.1.2 _ u
  refine .inr ⟨m,n,g,v,fun e => d (e.symm ▸ u),fun e => x ((single c mem h).mp e).2,
    fun e => y ((single c mem h).mp e).2,?_⟩
  rintro ⟨z,w,hm,hn⟩
  have ok (t) (e : t=m ∨ t=n) : Waiting (T+i) t := by
    rcases e with rfl|rfl
    · exact only _ g
    exact only _ v
  apply (on_loss c (chosen:=fun t => t=m ∨ t=n) ok mem h).mpr
    (.inr ⟨⟨m,.inl rfl,j⟩,⟨n,.inr rfl,u⟩⟩)
  exact ⟨z,w,by rintro t (rfl|rfl) <;> assumption⟩

end AtlasFrontier.LastFailure.Loss1662
