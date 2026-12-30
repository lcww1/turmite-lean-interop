import Marked196.Intervals
import GapTypes.Marked

/-! Determine the actual southeast corner and its phase for every
interrupted start, retaining even the marks dominated in the solver. -/
namespace AtlasFrontier.Short30.LLLLLRLLLRLRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open Diagonal (Contact)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] orbit

def contacts : List Contact := [
  ⟨3,411,423,(-7,30),4⟩,
  ⟨4, 89,215,(-8,28),5⟩,
  ⟨4,215,227,(-7,28),13⟩,
  ⟨4,227,229,(-7,29),8⟩,
  ⟨4,229,285,(-7,30),4⟩,
  ⟨4,285,411,(-6,30),4⟩,
  ⟨4,411,423,(-5,30),4⟩]

theorem located {r : Contact} {m i : Nat} (mem : r ∈ contacts) (hit : r.Covers m i) :
    axis.AtCorner band.word (86451+i) (196*m) r.cell r.phase ∧ ¬ Pass m (86451+i) := by
  have ok : (contacts.all fun r =>
      r.check axis plan 196 3 (grid.read at86451.board)) = true := by decide +kernel
  obtain ⟨rfl,lo,hi⟩ := hit
  exact Contact.sound solver (Comparison.state_at seg86451).2.2
    (List.all_eq_true.mp ok _ mem) lo hi

theorem coverage (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ¬ Pass m (86451+i) ↔ ∃ r ∈ contacts, r.Covers m i := by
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
  axis.AtCorner band.word (86451+i) (196*m) z c ∧ c ≠ 0

theorem blocks {m i : Nat} {z : Cell} {c : Nat} (h : Ink m i z c) :
    ¬ Pass m (86451+i) := by
  obtain ⟨⟨edge,off,phase⟩,ink⟩ := h
  rw [solver.tail.unchanged off (by omega)] at phase
  exact edge.blocked solver.tail (by omega) off (fun e => ink (phase.symm.trans e))

/-- The seven rows give every nonzero unread southeast corner after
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
    ¬ Pass m (86451+i) ↔ ∃ z c, Ink m i z c := by
  constructor
  · intro bad
    obtain ⟨r,mem,hit⟩ := (coverage _ _ hm late).mp bad
    exact ⟨r.cell,r.phase,(corner_iff _ _ hm late _ _).mpr ⟨r,mem,hit,rfl,rfl⟩⟩
  · rintro ⟨z,c,h⟩
    exact blocks h

end AtlasFrontier.Short30.LLLLLRLLLRLRLLR
