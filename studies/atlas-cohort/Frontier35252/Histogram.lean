import TurmiteInterop.GroupedVisits

/-! A table of counts in one natural number. Each code contributes one
unit to its own digit. The length check prevents carries even before
grouping. Keys need not be consecutive or require a total order. -/
namespace AtlasFrontier.Histogram
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

def pack (bits : Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => (1 <<< (bits*i)) + pack bits xs

def read (bits code i : Nat) := (code >>> (bits*i)) % (2^bits)

private def lower : List Nat → List Nat
  | [] => []
  | 0 :: xs => lower xs
  | (j+1) :: xs => j :: lower xs

private theorem size (xs : List Nat) : (lower xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [lower]
  | cons a xs ih => cases a <;> simp [lower] <;> omega

private theorem occurrences (xs : List Nat) (j : Nat) : (lower xs).count j = xs.count (j+1) := by
  induction xs with
  | nil => simp [lower]
  | cons a xs ih => cases a <;> simp [lower,List.count_cons,ih]

private theorem step (bits : Nat) (xs : List Nat) :
    pack bits xs = xs.count 0 + 2^bits * pack bits (lower xs) := by
  induction xs with
  | nil => simp [lower,pack]
  | cons a xs ih =>
    cases a with
    | zero => simp only [pack,lower,List.count_cons,ih,Nat.mul_zero,Nat.shiftLeft_zero]; simp;omega
    | succ j =>
      simp [pack,lower,ih,Nat.shiftLeft_eq,Nat.pow_mul,Nat.pow_add,Nat.mul_add]
      rw [Nat.mul_comm ((2^bits)^j),Nat.add_left_comm]

/-- No width assumption is needed for the index. Only the total number
of contributions must fit in one digit. -/
theorem exact_count {bits : Nat} {xs : List Nat} (short : xs.length < 2^bits) (i : Nat) :
    read bits (pack bits xs) i = xs.count i := by
  induction i generalizing xs with
  | zero =>
    have small := Nat.lt_of_le_of_lt (List.count_le_length (a:=0)) short
    simp only [read,step bits xs,Nat.mul_zero,Nat.shiftRight_zero,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  | succ i ih =>
    have small := Nat.lt_of_le_of_lt (List.count_le_length (a:=0)) short
    rw [read,step bits xs,Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.pow_succ,Nat.mul_comm _ (2^bits),
      ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt small,Nat.zero_add,← Nat.pow_mul,←Nat.shiftRight_eq_div_pow]
    exact (ih (Nat.lt_of_le_of_lt (size xs) short)).trans (occurrences xs i)

structure Table where
  bits : Nat
  slots : Nat
  index : Cell → Nat
  key : Nat → Cell
  code : Nat

namespace Table

def fits (a : Table) (z : Cell) := decide (a.index z < a.slots ∧ a.key (a.index z) = z)
def valid (a : Table) (xs : List Cell) :=
  decide (xs.length < 2^a.bits) && xs.all a.fits && (pack a.bits (xs.map a.index) == a.code)
def frequency (a : Table) (i : Nat) := read a.bits a.code i

variable {a : Table} {xs : List Cell}

theorem fits_of (ok : a.valid xs = true) {z : Cell} (hz : z ∈ xs) :
    a.index z < a.slots ∧ a.key (a.index z) = z :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 z hz)

theorem frequency_at (ok : a.valid xs = true) {z : Cell} (hz : a.key (a.index z) = z) :
    xs.count z = a.frequency (a.index z) := by
  have all := ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at all
  have short : (xs.map a.index).length < 2^a.bits := by rw [List.length_map]; exact all.1.1
  rw [frequency,← all.2,exact_count short,List.count_eq_countP,List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro x hx
  simp only [Function.comp_apply,beq_iff_eq]
  exact ⟨fun e => e ▸ rfl,fun e => by rw [← (fits_of ok hx).2,e,hz]⟩

def minimum (a : Table) (m : Nat) :=
  (List.range a.slots).all fun i => decide (a.frequency i = 0 ∨ m ≤ a.frequency i)

theorem check {m : Nat} {z : Cell} (ok : a.valid xs = true)
    (bound : a.minimum m = true) (pos : 0 < m)
    (witness : a.fits z = true ∧ a.frequency (a.index z) = m) :
    checkMinimum xs m = true := by
  have eq := (frequency_at ok (of_decide_eq_true witness.1).2).trans witness.2
  refine checkMinimum_iff.mpr ⟨?_,z,List.count_pos_iff.mp (by omega),eq⟩
  intro x mem
  have h := fits_of ok mem
  have aeq := frequency_at ok h.2
  have pos' := List.count_pos_iff.mpr mem
  have lo := of_decide_eq_true (List.all_eq_true.mp bound _ (List.mem_range.mpr h.1))
  omega

end Table
end AtlasFrontier.Histogram
