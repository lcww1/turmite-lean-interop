import GapReturn60

/-! Explanation of the nine gaps on the actual path. Each extremal mark
becomes the exact northwest corner throughout its interruption. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

namespace LastFailure.Diagonal

/-- A nonzero unread symbol at the intersection of two extreme edges
rules out every rectangle, including enlargements of the tight box. -/
theorem Edges.blocked {a : Diagonal} {w : Word} {T E S p m : Nat} {z : Cell}
    (c : a.Tail w T E p) (lo : T ≤ S) (idle : a.idle z)
    (ink : (orbit w T).symbols z ≠ 0)
    (edges : a.Edges w S (p*m) (a.X z) (a.Y z)) :
    ¬ Good w S (p*m) (scale a.d m) := by
  rintro ⟨V,r⟩
  apply ink
  apply c.absent lo r idle
  apply edges.forced r (fun t ht => c.never t (by omega)) idle
  exact ⟨0,by simp⟩

end LastFailure.Diagonal

namespace GapReturn60.LLLLLLRRLRRR

/-- The edge formula is independent of the marks and valid for all
positive multipliers throughout the 42-start profile. -/
theorem northwest (m k j : Nat) (hm : 0 < m) (hj : j < 42) :
    axis.Edges band.word (560150+98*k+31+j) (98*m)
      (axis.X (corner m k)) (axis.Y (corner m k)) := by
  have hull : Hull band.word (560150+(31+j)) 98 broad :=
    solver.hulls ⟨31,73,broad⟩ (by simp [plan,broad]) (31+j) (by simp) (by dsimp; omega)
  have a := (Diagonal.edges (a:=axis) (by decide) hull).later
    (fun t ht => solver.tail.tr t (by omega)) k
  have b := a.multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos solver.tail.positive hm
  rw [show 560150+98*k+31+j = 560150+(31+j)+98*k by omega]
  have x : axis.X (corner m k) = axis.high broad+k*axis.u+((m-1:Nat):Int)*axis.u := by
    simp [axis,Diagonal.X,Diagonal.high,broad,corner]
    omega
  have y : axis.Y (corner m k) = axis.low broad+k*axis.u := by
    simp [axis,Diagonal.Y,Diagonal.low,broad,corner]
  rwa [x,y]

/-- An obstruction proof using the actual marked cell, independent
of reading the classified band table. -/
theorem obstruction (m k j : Nat) (hm : 0 < m) (hj : j < 42)
    (mem : corner m k ∈ marks) : ¬ Pass m (560150+98*k+31+j) := by
  obtain ⟨off,ink⟩ := solver.boundary.marked _ mem
  exact Diagonal.Edges.blocked solver.tail (by omega) off ink (northwest m k j hm hj)

def index (z : Cell) : Nat := (z.1 - 57).toNat
def multiplier (z : Cell) : Nat := (z.2 - z.1 + 97).toNat

/-- Invert the two edge equations on all nine marks. -/
theorem inverse (z : Cell) (hz : z ∈ marks) :
    0 < multiplier z ∧ corner (multiplier z) (index z) = z := by
  have check : (marks.all fun u => decide (0 < multiplier u ∧
      corner (multiplier u) (index u) = u)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check z hz)

/-- Every mark supplies a gap and every gap is obtained this way. -/
theorem from_marks (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 560150 S ↔
      ∃ z ∈ marks, m = multiplier z ∧ S = 560181 + 98*index z := by
  rw [gaps _ _ hm]
  constructor
  · rintro ⟨k,mem,rfl⟩
    refine ⟨_,mem,?_⟩
    simp only [corner,multiplier,index]
    omega
  rintro ⟨z,hz,rfl,rfl⟩
  exact ⟨index z,by rwa [(inverse z hz).2],by omega⟩

end GapReturn60.LLLLLLRRLRRR
end AtlasFrontier
