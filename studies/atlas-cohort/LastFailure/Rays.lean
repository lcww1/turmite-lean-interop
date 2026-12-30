import Corner.Permanent

/-! Last contact of a cell with a discrete family of translated panels.
An offset of zero means no contact. A positive result is one plus the
last index. In particular, a jump over the panel is not a hit. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

def back (d : Cell) (k : Nat) (z : Cell) : Cell :=
  (z.1 - (k:Int)*d.1, z.2 - (k:Int)*d.2)

@[simp] theorem back_shift (d : Cell) (k : Nat) (z : Cell) :
    back d k (shift d k z) = z := by simp [back,shift]

@[simp] theorem shift_back (d : Cell) (k : Nat) (z : Cell) :
    shift d k (back d k z) = z := by simp [back,shift]

theorem add_shift (d : Cell) (i j : Nat) (z : Cell) :
    shift d i (shift d j z) = shift d (i+j) z := by
  simp [shift,Int.add_mul]; omega

private def edge (a n x u : Int) : Int :=
  if 0 < u then (x-a)/u else (a+n-1-x)/(-u)

private def limit (W : Panel) (d z : Cell) : Int :=
  let x := edge W.west W.width z.1 d.1
  let y := edge W.south W.height z.2 d.2
  if d.1 = 0 then y else if d.2 = 0 then x else min x y

/-- Use the receding edge on each moving axis. Check both stationary
axes and advancing edges by actual membership at the candidate index. -/
def contact (W : Panel) (d z : Cell) : Nat :=
  let j := limit W d z
  if 0 ≤ j ∧ W.Inside (back d j.toNat z) then j.toNat+1 else 0

private theorem edge_spec {a n x u i : Int} (h : u ≠ 0) :
    i ≤ edge a n x u ↔ (if 0 < u then a ≤ x-i*u else x-i*u < a+n) := by
  unfold edge
  split
  next pos => rw [Int.le_ediv_iff_mul_le pos]; omega
  next neg => rw [Int.le_ediv_iff_mul_le (show 0 < -u by omega),Int.mul_neg]; omega

private theorem retreat {a n x u i j : Int} (le : i ≤ j)
    (hit : a ≤ x-i*u ∧ x-i*u < a+n)
    (bound : u ≠ 0 → j ≤ edge a n x u) :
    a ≤ x-j*u ∧ x-j*u < a+n := by
  by_cases stop : u = 0
  · subst u; simp at *; exact hit
  have b := (edge_spec stop).mp (bound stop)
  split at b
  · have := Int.mul_le_mul_of_nonneg_right le (show 0 ≤ u by omega); omega
  · have := Int.mul_le_mul_of_nonpos_right le (show u ≤ 0 by omega); omega

theorem contact_spec {W : Panel} {d z : Cell} (hd : d ≠ (0,0)) (k : Nat) :
    k < contact W d z ↔ ∃ j : Nat, k ≤ j ∧ W.Inside (back d j z) := by
  constructor
  · unfold contact
    dsimp only
    split
    next h => exact fun hk => ⟨_,Nat.le_of_lt_succ hk,h.2⟩
    next => omega
  rintro ⟨i,ki,hit⟩
  simp only [Panel.Inside,back] at hit
  have hx (h : d.1 ≠ 0) : (i:Int) ≤ edge W.west W.width z.1 d.1 := by
    apply (edge_spec h).mpr; split <;> omega
  have hy (h : d.2 ≠ 0) : (i:Int) ≤ edge W.south W.height z.2 d.2 := by
    apply (edge_spec h).mpr; split <;> omega
  have ne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_cases x : d.1 = 0
    · exact Or.inr (fun y => hd (Prod.ext x y))
    · exact Or.inl x
  let j := limit W d z
  have b : (i:Int) ≤ j ∧
      (d.1 ≠ 0 → j ≤ edge W.west W.width z.1 d.1) ∧
      (d.2 ≠ 0 → j ≤ edge W.south W.height z.2 d.2) := by
    unfold j limit
    dsimp only
    split
    · omega
    · split <;> omega
  have e : (j.toNat:Int) = j := by omega
  have mem : W.Inside (back d j.toNat z) := by
    simp only [Panel.Inside,back,e]
    have x := retreat b.1 ⟨hit.1,hit.2.1⟩ b.2.1
    exact ⟨x.1,x.2,retreat b.1 hit.2.2 b.2.2⟩
  change k < if 0 ≤ j ∧ W.Inside (back d j.toNat z) then j.toNat+1 else 0
  rw [ite_eq_left ⟨by omega,mem⟩]
  omega

def peak {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => max (f x) (peak f xs)

theorem peak_spec {α : Type} (f : α → Nat) (xs : List α) (k : Nat) :
    k < peak f xs ↔ ∃ x ∈ xs, k < f x := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak,← ih]; omega

/-- First successful cycle for this departure hull and conflict list. -/
def height (D : List Cell) (W : Panel) (d : Cell) := peak (contact W d) D

theorem height_spec {W : Panel} {d : Cell} (hd : d ≠ (0,0)) (D : List Cell) (k : Nat) :
    k < height D W d ↔ ∃ z ∈ D, ∃ j, k ≤ j ∧ W.Inside (back d j z) := by
  simp only [height,peak_spec,contact_spec hd]

end AtlasFrontier.LastFailure
