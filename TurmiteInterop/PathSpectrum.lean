module

public import TurmiteInterop.VisitTransport

/-! All candidate lags, including nonminimal ones, on an arbitrary fixed path. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

def scale (v : Cell) (d : Nat) : Cell := (d*v.1,d*v.2)

theorem scale_inj {v : Cell} (hv : v ≠ (0,0)) {a b : Nat}
    (e : scale v a = scale v b) : a = b := by
  by_cases h : v.1 = 0
  · have n : v.2 ≠ 0 := fun g => hv (Prod.ext h g)
    have eq := Int.eq_of_mul_eq_mul_right n (congrArg Prod.snd e : (a:Int)*v.2 = b*v.2)
    omega
  · have eq := Int.eq_of_mul_eq_mul_right h (congrArg Prod.fst e : (a:Int)*v.1 = b*v.1)
    omega

theorem scale_ne {v : Cell} (hv : v ≠ (0,0)) {a : Nat} (ha : 0 < a) :
    scale v a ≠ (0,0) := by
  intro eq
  have e : scale v a = scale v 0 := by rw [eq]; simp [scale]
  have := scale_inj hv e
  omega

private theorem shift_cancel {a b x : Cell} (e : shift a x = shift b x) : a = b := by
  simp only [shift,Prod.mk.injEq] at e
  apply Prod.ext <;> omega

variable {w : Word} {s r : State} {N p q K : Nat} {v : Cell}

theorem iterate (tr : Translates w s N p v) (d : Nat) :
    Translates w s N (p*d) (scale v d) := by
  intro t ht
  induction d with
  | zero => simp [scale,shift]
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, tr _ (by omega), ih]
    apply Prod.ext <;> simp [shift,scale,Int.add_mul] <;> omega

namespace Plan
variable (h : Plan w s)

include h in
theorem displacement {B : Nat} (tr : Translates w s B q v) (hq : 0 < q) :
    v ≠ (0,0) := by
  intro e
  subst v
  obtain ⟨A,_,away⟩ := avoids h.tr h.positive h.moves [pos w s B]
  have hit := iterate tr A B (Nat.le_refl _)
  simp [scale,shift] at hit
  exact away (B+q*A) (by have := Nat.le_mul_of_pos_left A hq; omega)
    (List.mem_singleton.mpr hit)

/-- Subtract the least translating lag until no positive remainder remains. -/
theorem multiples (hq : 0 < q) {B : Nat} (tr : Translates w s B q v) :
    ∃ d, 0 < d ∧ q = h.p*d ∧ v = scale h.v d := by
  induction q using Nat.strongRecOn generalizing B v with
  | ind q ih =>
    have lo := h.minimal q ⟨hq,v,h.displacement tr hq,B,tr⟩
    have hp := h.positive
    by_cases eq : q = h.p
    · subst q
      refine ⟨1,by decide,by simp,?_⟩
      have e := (tr (max B h.N) (by omega)).symm.trans (h.tr _ (by omega))
      simpa [scale] using (show v = h.v from shift_cancel e)
    let u := (v.1-h.v.1, v.2-h.v.2)
    have sub : Translates w s (max B h.N) (q-h.p) u := by
      intro t ht
      have e := h.tr (t+(q-h.p)) (by omega)
      rw [show t+(q-h.p)+h.p=t+q by omega, tr t (by omega)] at e
      simp only [shift,Prod.mk.injEq] at e
      apply Prod.ext <;> simp only [u,shift] <;> omega
    obtain ⟨d,hd,period,vec⟩ := ih (q-h.p) (by omega) (by omega) sub
    refine ⟨d+1,by omega,by rw [Nat.mul_succ]; omega,?_⟩
    simp only [u,scale,Prod.mk.injEq] at vec
    apply Prod.ext <;> simp [scale,Int.add_mul] <;> omega

/-- Eventual period of the sequence of *initial* phases along the reference path.
No simulation of the recoloured walk is required. -/
def InitialPeriod (r : State) (d : Nat) : Prop :=
  ∃ A, ∀ t, A ≤ t → r.symbols (pos w s (t+h.p*d)) = r.symbols (pos w s t)

theorem repeat_iff (ok : Valid w r) (path : Follows w s r) (hq : 0 < q) :
    (∃ A, Repeats w r A q v) ↔
      ∃ d, 0 < d ∧ q = h.p*d ∧ v = scale h.v d ∧ h.InitialPeriod r d := by
  obtain ⟨K,c⟩ := h.clear_exists
  constructor
  · rintro ⟨A,rep⟩
    have tr := rep.translates
    unfold Translates at tr
    rw [path.2] at tr
    obtain ⟨d,hd,rfl,rfl⟩ := h.multiples hq tr
    refine ⟨d,hd,rfl,rfl,max A K,fun t ht => ?_⟩
    exact (h.read_blocks c ok path (t := t) (by omega) d).mp (rep t (by omega)).2.2
  · rintro ⟨d,_,rfl,rfl,A,bits⟩
    refine ⟨max K A,fun t ht => ?_⟩
    have low := c.1
    rw [path.2,headings path,headings path]
    exact ⟨iterate h.tr d t (by omega),moved_heading (iterate h.tr d) (by omega),
      (h.read_blocks c ok path (by omega) d).mpr (bits t (by omega))⟩

/-- Full machine trace spectrum, preserving both lag and drift. -/
theorem spectrum {n : Nat} (len : w.turns.length = n+1) (ok : Valid w r)
    (path : Follows w s r) (hq : 0 < q) :
    Observed (machine w n) (encode r n) q (point v) ↔
      ∃ d, 0 < d ∧ q = h.p*d ∧ v = scale h.v d ∧ h.InitialPeriod r d :=
  (observed_iff len ok).trans (h.repeat_iff ok path hq)

theorem lag_iff {n : Nat} (len : w.turns.length = n+1) (ok : Valid w r)
    (path : Follows w s r) :
    ObsPeriod (machine w n) (encode r n) q ↔
      ∃ d, 0 < d ∧ q = h.p*d ∧ h.InitialPeriod r d := by
  constructor
  · rintro ⟨hq,u,_,obs⟩
    rw [← point_pair u] at obs
    obtain ⟨d,hd,e,_,bits⟩ := (h.spectrum len ok path hq).mp obs
    exact ⟨d,hd,e,bits⟩
  · rintro ⟨d,hd,rfl,bits⟩
    have pos := Nat.mul_pos h.positive hd
    refine ⟨pos,point (scale h.v d),?_,(h.spectrum len ok path pos).mpr ⟨d,hd,rfl,rfl,bits⟩⟩
    have nz := scale_ne h.moves hd
    by_cases he : (scale h.v d).1 = 0
    · exact ⟨1,fun g => nz (Prod.ext he g)⟩
    · exact ⟨0,he⟩

end Plan
end TurmiteInterop.Itinerary
