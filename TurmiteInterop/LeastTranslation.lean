module

public import TurmiteInterop.PathSpectrum

/-!
# Least translating lag from a single chronological position block

A shorter fundamental lag q would repeat d times, with p = q*d and
v = d*u. One pair of sites q steps apart with a different scaled
displacement excludes this d. No heading or colour data is required.
-/
@[expose] public section
set_option autoImplicit false

namespace TurmiteInterop.Itinerary

variable {w : Word} {s : State} {N M p q : Nat} {v u : Cell}

/-- A second eventual translation already holds at the first one's cut.
Shift past its onset, apply it there, then cancel the common translation. -/
theorem pullback_translation (tr : Translates w s N p v) (hp : 0 < p)
    (other : Translates w s M q u) : Translates w s N q u := by
  intro t ht
  have far := Nat.le_mul_of_pos_left M hp
  have eq := other (t+p*M) (by omega)
  rw [show t+p*M+q = t+q+p*M by omega, iterate tr M _ (by omega), iterate tr M t ht] at eq
  simp only [shift,Prod.mk.injEq] at eq
  apply Prod.ext <;> simp only [shift] <;> omega

/-- In chronological order, look for a pair inconsistent with d copies. -/
def excludesCopies (xs : List Cell) (v : Cell) (p d : Nat) : Bool :=
  let q := p/d
  (List.range (p-q)).any fun i =>
    let a := xs[i]?.getD (0,0)
    let b := xs[i+q]?.getD (0,0)
    scale (b.1-a.1,b.2-a.2) d != v

/-- The number of copies cannot exceed the absolute value of any
nonzero component. Use the first such component for a small search. -/
def copyLimit (v : Cell) : Nat :=
  if v.1 = 0 then v.2.natAbs else v.1.natAbs

def checkLeast (xs : List Cell) (v : Cell) (p : Nat) : Bool :=
  (List.range (copyLimit v+1)).all fun d =>
    d ≤ 1 || p % d != 0 || excludesCopies xs v p d

theorem copyLimit_bound (hu : u ≠ (0,0)) {d : Nat} (hd : 0 < d) :
    d ≤ copyLimit (scale u d) := by
  by_cases h : u.1 = 0
  · have k : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    simp [copyLimit,scale,h,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have nz : (d : Int)*u.1 ≠ 0 := Int.mul_ne_zero (by omega) h
    simp [copyLimit,scale,nz,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)

theorem checkLeast_sound (ok : Valid w s) (hp : 0 < p) (hv : v ≠ (0,0))
    (tr : Translates w s N p v)
    (test : checkLeast ((List.range p).map fun i => pos w s (N+i)) v p = true) :
    LeastLag (PosPeriod w s) p := by
  obtain ⟨h⟩ := plan_exists ok ⟨N,p,v,hp,hv,tr⟩
  obtain ⟨d,hd,period,disp⟩ := h.multiples hp tr
  have bound : d ≤ copyLimit v := disp.symm ▸ copyLimit_bound h.moves hd
  suffices d = 1 by
    rw [this,Nat.mul_one] at period
    exact ⟨⟨hp,v,hv,N,tr⟩,fun r hr => period ▸ h.minimal r hr⟩
  apply Classical.byContradiction
  intro ne
  have div : p % d = 0 := by rw [period,Nat.mul_mod_left]
  have lag : p / d = h.p := by rw [period,Nat.mul_div_cancel _ hd]
  have reject := List.all_eq_true.mp test d (List.mem_range.mpr (Nat.lt_succ_of_le bound))
  have big : ¬ d ≤ 1 := by omega
  simp only [big,decide_false,div,bne_self_eq_false,Bool.false_or,excludesCopies,
    lag,List.any_eq_true] at reject
  obtain ⟨i,hi,bad⟩ := reject
  have lt := List.mem_range.mp hi
  have eq := pullback_translation tr hp h.tr (N+i) (by omega)
  rw [Nat.add_assoc] at eq
  have cancel (x y : Int) : x + y - x = y := by omega
  simp only [List.getElem?_map,List.getElem?_range (show i < p by omega),
    List.getElem?_range (show i+h.p < p by omega),Option.map_some,Option.getD_some,eq,
    shift,cancel,bne_iff_ne] at bad
  exact bad disp.symm

end TurmiteInterop.Itinerary
