module

public import TurmiteInterop.LastDeparture

/-! Exact last departures from one chronological block. The integer quotient
proposes the only possible copy. Equality in both coordinates is checked. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Onset
open Itinerary

def copyIndex (v x y : Cell) : Nat :=
  if v.1 = 0 then ((y.2-x.2)/v.2).toNat else ((y.1-x.1)/v.1).toNat

theorem copyIndex_shift {v : Cell} (hv : v ≠ (0,0)) (x : Cell) (n : Nat) :
    copyIndex v x (shift (scale v n) x) = n := by
  have cancel (a b : Int) : a+b-a=b := by omega
  unfold copyIndex
  split
  next h =>
    have nz : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    simp [shift,scale,cancel,Int.mul_ediv_cancel _ nz]
  next h => simp [shift,scale,cancel,Int.mul_ediv_cancel _ h]

def later (v : Cell) (x y : Cell × Nat) : Bool :=
  let n := copyIndex v x.1 y.1
  decide (y.2 < x.2 ∨ 0 < n) && decide (shift (scale v n) x.1 = y.1)

def lastIndices (xs : List Cell) (v : Cell) : List Nat :=
  let sites := xs.zipIdx
  (sites.filter fun y => !(sites.any fun x => later v x y)).map Prod.snd

def block (w : Word) (s : State) (N p : Nat) : List Cell :=
  (List.range p).map fun i => pos w s (N+i)

variable {w : Word} {s : State} {N p i j : Nat} {v x : Cell}

private theorem indexed :
    (x,i) ∈ (block w s N p).zipIdx ↔ i < p ∧ x = pos w s (N+i) := by
  simp only [List.mem_iff_getElem,List.length_zipIdx,block,List.length_map,List.length_range,
    List.getElem_zipIdx,List.getElem_map,List.getElem_range,Nat.zero_add,Prod.mk.injEq]
  constructor
  · rintro ⟨k,lt,e,rfl⟩
    exact ⟨lt,e.symm⟩
  · rintro ⟨lt,rfl⟩
    exact ⟨i,lt,rfl,rfl⟩

theorem lastIndices_iff (tr : Translates w s N p v) (hp : 0 < p) (hv : v ≠ (0,0))
    (hj : j < p) : j ∈ lastIndices (block w s N p) v ↔ Last w s (N+j) := by
  simp only [lastIndices,List.mem_map,List.mem_filter,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨⟨y,k⟩,⟨mem,no⟩,rfl⟩ t ht hit
    obtain ⟨_,rfl⟩ := indexed.mp mem
    let i := (t-N)%p
    let n := (t-N)/p
    have hi : i < p := Nat.mod_lt _ hp
    have decomp : i+p*n = t-N := Nat.mod_add_div _ _
    rw [show t=N+i+p*n by omega, iterate tr n (N+i) (by omega)] at hit
    have order : k < i ∨ 0 < n := by
      by_cases z : n = 0
      · rw [z,Nat.mul_zero] at decomp; omega
      · exact .inr (Nat.pos_of_ne_zero z)
    apply no
    refine ⟨(_,i),indexed.mpr ⟨hi,rfl⟩,?_⟩
    simp only [later,← hit,copyIndex_shift hv,order,decide_true,Bool.and_self]
  · intro last
    refine ⟨(_,j),⟨indexed.mpr ⟨hj,rfl⟩,?_⟩,rfl⟩
    rintro ⟨⟨x,i⟩,mem,h⟩
    obtain ⟨hi,rfl⟩ := indexed.mp mem
    simp only [later,Bool.and_eq_true,decide_eq_true_eq] at h
    let n := copyIndex v (pos w s (N+i)) (pos w s (N+j))
    have ord : j < i ∨ 0 < n := h.1
    have gt : N+j < N+i+p*n := by
      rcases ord with lt|nz
      · omega
      · have := Nat.le_mul_of_pos_right p nz; omega
    apply last _ gt
    rw [iterate tr n (N+i) (by omega)]
    exact h.2

end TurmiteInterop.Onset
