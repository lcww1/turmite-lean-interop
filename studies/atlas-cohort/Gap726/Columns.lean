import Gap726.Corners
import GapTypes.Blocker

/-! Resolve every obstruction, including the cells discarded by dominance.
A column grows from its top down to the current southeast corner.
No positive translated copy contributes, even at the longest lag. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure Rectangle
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def top (m : Nat) : Int := if m = 1 then -21 else if m = 2 then -34 else -43

def column (r : Contact) : Panel :=
  ⟨r.cell.1,r.cell.2,1,(top r.m-r.cell.2+1).toNat⟩

private theorem single {r : Contact} (mem : r ∈ contacts) :
    marks.filter (axis.reaches (axis.X r.cell) (axis.Y r.cell) r.m) =
      [(r.cell.1,top r.m)] := by
  have check : (contacts.all fun s => decide
    (marks.filter (axis.reaches (axis.X s.cell) (axis.Y s.cell) s.m) =
      [(s.cell.1,top s.m)])) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ mem)

private theorem full {r : Contact} (mem : r ∈ contacts) {z : Cell}
    (hz : (column r).Inside z) : axis.idle z ∧ (orbit band.word 101300).symbols z ≠ 0 ∧ axis.Q z := by
  have ok : (contacts.all fun s => (column s).cells.all fun u => decide
      (axis.idle u ∧ grid.read at101300.board u ≠ 0 ∧ axis.Q u)) = true := by decide +kernel
  rw [(Comparison.state_at seg101300).2.2]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok r mem) _ ((column r).covers hz))

/-- This predicate refers only to the actual orbit and its tight departure hull. -/
def Blocks (m i j : Nat) (z : Cell) := axis.Blocker band.word (101300+i) 726 m j z

private theorem after {m i : Nat} (late : waitFor m ≤ i) : 101300+27 ≤ 101300+i := by
  unfold waitFor at late
  repeat' first | split at late | omega

theorem prevents {m i j : Nat} {z : Cell} (h : Blocks m i j z) : ¬ Pass m (101300+i) := by
  obtain ⟨off,nz,V,hull,v,hv,rfl⟩ := h
  rintro ⟨B,b⟩
  rw [solver.tail.unchanged off (by omega)] at nz
  apply nz
  apply solver.tail.absent (by omega) b off
  exact ⟨v,j,hull.minimal _ (panel_closed _) b.inside _ hv,rfl⟩

/-- Exact physical blockers at every time after first success, for every copy.
The full column is present, including marks absent from the search list. -/
theorem column_iff (m i j : Nat) (hm : 0 < m) (late : waitFor m ≤ i) (z : Cell) :
    Blocks m i j z ↔ j = 0 ∧ ∃ r ∈ contacts, r.Covers m i ∧
      z.1 = r.cell.1 ∧ r.cell.2 ≤ z.2 ∧ z.2 ≤ top m := by
  constructor
  · intro h
    obtain ⟨r,mem,hit⟩ := (coverage _ _ hm late).mp (prevents h)
    have edge := (located mem hit).1.1
    obtain ⟨off,ink,q,hx,hy⟩ :=
      (solver.tail.blocker_iff (by omega) (after late) hm edge).mp h
    obtain ⟨a,listed,x,y⟩ := solver.boundary.dominates z q off ink
    have reach : a ∈ marks.filter (axis.reaches (axis.X r.cell) (axis.Y r.cell) r.m) := by
      refine List.mem_filter.mpr ⟨listed,?_⟩
      rw [← hit.1,Diagonal.reaches_iff solver.tail.pos hm]
      exact ⟨j,by omega,by omega⟩
    rw [single mem,List.mem_singleton] at reach
    subst a
    have zero : j = 0 := by
      apply Classical.byContradiction
      intro no
      have hj : (0:Int) < j := by omega
      have pos := Int.mul_pos hj (Int.mul_pos (show (0:Int) < m by omega) solver.tail.pos)
      change axis.Y z ≤ axis.Y r.cell at y
      omega
    subst j
    refine ⟨rfl,r,mem,hit,?_⟩
    simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,hit.1] at hx hy x y ⊢
    omega
  rintro ⟨rfl,r,mem,hit,x,y,b⟩
  have hz : (column r).Inside z := by
    rw [hit.1] at b
    simp only [column,Panel.Inside]
    omega
  obtain ⟨off,nz,q⟩ := full mem hz
  apply (solver.tail.blocker_iff (by omega) (after late) hm (located mem hit).1.1).mpr
  refine ⟨off,nz,q,?_⟩
  simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,x,y]

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
