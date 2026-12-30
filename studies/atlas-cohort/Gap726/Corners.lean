import Gap726.Intervals
import GapTypes.Marked

/-! Determine the actual southeast corner and its phase for every
interrupted start, retaining even the marks dominated in the solver. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open Diagonal (Contact)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] orbit

def contacts : List Contact := [
  ⟨1,201,227,(-36,-21),2⟩,
  ⟨1,227,257,(-36,-22),2⟩,
  ⟨1,257,319,(-36,-23),2⟩,
  ⟨1,319,349,(-36,-24),2⟩,
  ⟨1,349,713,(-36,-25),1⟩,
  ⟨2,1045,1075,(-41,-34),1⟩,
  ⟨2,1075,1439,(-41,-35),1⟩,
  ⟨3,1709,1771,(-46,-43),2⟩,
  ⟨3,1771,1801,(-46,-44),3⟩,
  ⟨3,1801,2165,(-46,-45),3⟩]

theorem located {r : Contact} {m i : Nat} (mem : r ∈ contacts) (hit : r.Covers m i) :
    axis.AtCorner band.word (101300+i) (726*m) r.cell r.phase ∧ ¬ Pass m (101300+i) := by
  have ok : (contacts.all fun r =>
      r.check axis plan 726 3 (grid.read at101300.board)) = true := by decide +kernel
  obtain ⟨rfl,lo,hi⟩ := hit
  exact Contact.sound solver (Comparison.state_at seg101300).2.2
    (List.all_eq_true.mp ok _ mem) lo hi

theorem coverage (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ¬ Pass m (101300+i) ↔ ∃ r ∈ contacts, r.Covers m i := by
  rw [schedule _ _ hm]
  simp [contacts,Contact.Covers]
  omega

theorem unique {S q : Nat} {z z' : Cell}
    (e : axis.Edges band.word S q (axis.X z) (axis.Y z))
    (f : axis.Edges band.word S q (axis.X z') (axis.Y z')) : z = z' := by
  have x {u v : Cell} (a : axis.Edges band.word S q (axis.X u) (axis.Y u))
      (b : axis.Edges band.word S q (axis.X v) (axis.Y v)) :
      axis.X u ≤ axis.X v ∧ axis.Y v ≤ axis.Y u := by
    obtain ⟨i,hi,xi⟩ := a.right
    obtain ⟨j,hj,yj⟩ := a.floor
    rw [← xi,← yj]
    exact ⟨(b.bounds _ hi).1,(b.bounds _ hj).2⟩
  have ab := x e f
  have ba := x f e
  simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at ab ba
  exact Prod.ext (by omega) (by omega)

def Ink (m i : Nat) (z : Cell) (c : Nat) :=
  axis.AtCorner band.word (101300+i) (726*m) z c ∧ c ≠ 0

theorem blocks {m i : Nat} {z : Cell} {c : Nat} (h : Ink m i z c) :
    ¬ Pass m (101300+i) := by
  obtain ⟨⟨edge,off,phase⟩,ink⟩ := h
  rw [solver.tail.unchanged off (by omega)] at phase
  exact edge.blocked solver.tail (by omega) off (fun e => ink (phase.symm.trans e))

/-- The ten rows give every nonzero unread southeast corner after
the first success. This includes exact signed coordinates and colours. -/
theorem corner_iff (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) (z : Cell) (c : Nat) :
    Ink m i z c ↔ ∃ r ∈ contacts, r.Covers m i ∧ z = r.cell ∧ c = r.phase := by
  constructor
  · intro ink
    obtain ⟨r,mem,hit⟩ := (coverage m i hm late).mp (blocks ink)
    have e := (located mem hit).1
    have id := unique ink.1.1 e.1
    subst z
    exact ⟨r,mem,hit,rfl,ink.1.2.2.symm.trans e.2.2⟩
  rintro ⟨r,mem,hit,rfl,rfl⟩
  have nz : (contacts.all fun r => decide (r.phase ≠ 0)) = true := by decide
  exact ⟨(located mem hit).1,of_decide_eq_true (List.all_eq_true.mp nz r mem)⟩

/-- On this path a failure after the initial wait is equivalent to a
nonzero unread cell at the actual southeast corner. -/
theorem marked_iff (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ¬ Pass m (101300+i) ↔ ∃ z c, Ink m i z c := by
  constructor
  · intro bad
    obtain ⟨r,mem,hit⟩ := (coverage _ _ hm late).mp bad
    exact ⟨r.cell,r.phase,(corner_iff _ _ hm late _ _).mpr ⟨r,mem,hit,rfl,rfl⟩⟩
  · rintro ⟨z,c,h⟩
    exact blocks h

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
