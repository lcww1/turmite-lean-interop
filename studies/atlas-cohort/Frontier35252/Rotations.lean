import Frontier35252.Tables

/-! Exact residue counts and least cyclic periods of their rows. -/
namespace AtlasFrontier.Histogram
open TurmiteInterop
set_option autoImplicit false

def Table.lookup (a : Table) (z : Cell) :=
  if a.fits z then a.frequency (a.index z) else 0

theorem Table.count_eq {a : Table} {xs : List Cell} (ok : a.valid xs = true) (z : Cell) :
    xs.count z = a.lookup z := by
  unfold lookup
  split
  · rename_i yes
    exact frequency_at ok (of_decide_eq_true yes).2
  · rename_i no
    exact List.count_eq_zero_of_not_mem (fun mem => no (decide_eq_true (fits_of ok mem)))

theorem Table.in_range {a : Table} {xs : List Cell} (ok : a.valid xs = true)
    {z : Cell} (mem : z ∈ xs) : ∃ i < a.slots, z = a.key i :=
  ⟨_,(fits_of ok mem).1,(fits_of ok mem).2.symm⟩

/-- The smallest strictly positive rotation preserving all counts. -/
def Least (ns : List Nat) (r : Nat) : Prop :=
  0 < r ∧ ns.rotateLeft r = ns ∧ ∀ j, 0 < j → j < r → ns.rotateLeft j ≠ ns

def test (ns : List Nat) (r : Nat) :=
  decide (0 < r) && (ns.rotateLeft r == ns) &&
    (List.range r).all fun j => j == 0 || !(ns.rotateLeft j == ns)

theorem test_iff {ns : List Nat} {r : Nat} : test ns r = true ↔ Least ns r := by
  simp only [test,Least,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true,List.mem_range,Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨pos,same⟩,all⟩
    exact ⟨pos,same,fun j hj lt => (all _ lt).resolve_left (by omega)⟩
  · rintro ⟨pos,same,least⟩
    exact ⟨⟨pos,same⟩,fun j lt => (Nat.eq_zero_or_pos j).imp_right (fun h => least j h lt)⟩

end AtlasFrontier.Histogram

namespace AtlasFrontier.Histogram
open TurmiteInterop
set_option autoImplicit false

/-- For drift (w,−a*w), index each line by s = a*x+y and put residue
x in slot x, from 0 to w−1. An unoccupied class contributes zero. -/
def profile (xs : List Cell) (w : Nat) (a s : Int) : List Nat :=
  (List.range w).map fun (i : Nat) => xs.count ((i:Int),s-a*i)

def row (t : Table) (w : Nat) (a s : Int) : List Nat :=
  (List.range w).map fun (i : Nat) => t.lookup ((i:Int),s-a*i)

theorem profile_eq {t : Table} {xs : List Cell} (ok : t.valid xs = true)
    (w : Nat) (a s : Int) : profile xs w a s = row t w a s := by
  simp only [profile,row,Table.count_eq ok]

/-- Occupied classes, singleton classes and lines containing a singleton. -/
def stats (f : Int → List Nat) (lo : Int) (n : Nat) :=
  let rs := (List.range n).map fun (i : Nat) => f (lo+i)
  ((rs.map fun l => l.countP (· != 0)).sum,
   (rs.map fun l => l.count 1).sum,rs.countP (·.contains 1))

end AtlasFrontier.Histogram
