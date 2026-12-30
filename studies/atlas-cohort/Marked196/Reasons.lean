import Marked196.Corners
import GapTypes.Slide

/-! Distinguish the actual corner from the extremal marks in the proof.
Two marks overlap for fourteen starts. Only one remains at recovery. -/
namespace AtlasFrontier.Short30.LLLLLRLLLRLRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure Rectangle
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

/-- A listed mark in the sweep of the tight box. No reference to any
particular corner or to the computed interruption table. -/
def Obstructs (m i : Nat) (z : Cell) :=
  z ∈ marks ∧ ∃ H L, axis.Edges band.word (86451+i) (196*m) H L ∧ axis.Reached H L m z

theorem explains (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ¬ Pass m (86451+i) ↔ ∃ z, Obstructs m i z := by
  have start : 86451+33 ≤ 86451+i := by unfold waitFor at late;repeat' first | split at late | omega
  constructor
  · intro no
    obtain ⟨r,mem,h⟩ := (coverage m i hm late).mp no
    have e := (located mem h).1.1
    obtain ⟨z,hz,here⟩ := Classical.byContradiction (fun miss =>
      no ((solver.tail.powered solver.boundary (by omega) start hm e).mpr miss))
    exact ⟨z,hz,_,_,e,here⟩
  rintro ⟨z,hz,H,L,e,here⟩ yes
  exact (solver.tail.powered solver.boundary (by omega) start hm e).mp yes ⟨z,hz,here⟩

private theorem at_row (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) (z : Cell) :
    Obstructs m i z ↔ ∃ r ∈ contacts, r.Covers m i ∧
      z ∈ marks.filter (axis.reaches (axis.X r.cell) (axis.Y r.cell) r.m) := by
  constructor
  · intro h
    obtain ⟨r,mem,hit⟩ := (coverage m i hm late).mp ((explains m i hm late).mpr ⟨z,h⟩)
    refine ⟨r,mem,hit,List.mem_filter.mpr ⟨h.1,?_⟩⟩
    rw [← hit.1,Diagonal.reaches_iff solver.tail.pos hm]
    have f := (located mem hit).1.1
    obtain ⟨_,H,L,e,here⟩ := h
    obtain ⟨u,hu,x⟩ := e.right
    obtain ⟨v,hv,y⟩ := e.floor
    have hi := (f.bounds _ hu).1
    have lo := (f.bounds _ hv).2
    obtain ⟨j,x',y'⟩ := here
    exact ⟨j,by omega,by omega⟩
  rintro ⟨r,mem,hit,h⟩
  obtain ⟨hz,here⟩ := List.mem_filter.mp h
  rw [← hit.1,Diagonal.reaches_iff solver.tail.pos hm] at here
  exact ⟨hz,_,_,(located mem hit).1.1,here⟩

/-- Exact responsibility of the compressed marks for all interruptions.
The third mark can contribute to an initial wait only. -/
theorem obstruction_iff (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) (z : Cell) :
    Obstructs m i z ↔
      (z = (-8,29) ∧ m = 4 ∧ 89 ≤ i ∧ i < 229) ∨
      (z = (-7,30) ∧ ((m = 3 ∧ 411 ≤ i) ∨ (m = 4 ∧ 215 ≤ i)) ∧ i < 423) := by
  let active (r : Contact) := marks.filter (axis.reaches (axis.X r.cell) (axis.Y r.cell) r.m)
  let rows := contacts.map fun r => (r.m,r.lo,r.stop,active r)
  have eq : rows = [(3,411,423,[(-7,30)]),(4,89,215,[(-8,29)]),
      (4,215,227,[(-8,29),(-7,30)]),(4,227,229,[(-8,29),(-7,30)]),
      (4,229,285,[(-7,30)]),(4,285,411,[(-7,30)]),(4,411,423,[(-7,30)])] :=
    by decide +kernel
  have bind : Obstructs m i z ↔
      ∃ r ∈ rows, m = r.1 ∧ r.2.1 ≤ i ∧ i < r.2.2.1 ∧ z ∈ r.2.2.2 := by
    rw [at_row m i hm late]
    constructor
    · rintro ⟨r,mem,⟨eq,l,h⟩,hz⟩
      exact ⟨_,List.mem_map.mpr ⟨r,mem,rfl⟩,eq,l,h,hz⟩
    rintro ⟨v,mem,eq,l,h,hz⟩
    obtain ⟨r,memR,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,memR,⟨eq,l,h⟩,hz⟩
  rw [bind,eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  rcases z with ⟨x,y⟩
  simp only [Prod.mk.injEq]
  omega

/-- Both lower edges leave the same last extremal mark at offset 423.
For the longer lag its final x-coordinate is two columns inside. -/
theorem last_mark (m i : Nat) (h : m = 3 ∨ m = 4) (lo : 411 ≤ i) (hi : i < 423) :
    (∀ z, Obstructs m i z ↔ z = (-7,30)) ∧
    Ink m i (if m = 3 then (-7,30) else (-5,30)) 4 ∧ Pass m 86874 := by
  have hm : 0 < m := by omega
  have late : waitFor m ≤ i := by unfold waitFor;split <;> omega
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [obstruction_iff _ _ hm late]
    simp [show ¬ i < 229 by omega,lo,hi,show 215 ≤ i by omega,h]
  · rw [corner_iff _ _ hm late]
    rcases h with rfl|rfl
    · exact ⟨contacts[0],List.getElem_mem _,⟨rfl,lo,hi⟩,rfl,rfl⟩
    exact ⟨contacts[6],List.getElem_mem _,⟨rfl,lo,hi⟩,rfl,rfl⟩
  rw [exact_schedule _ _ hm]
  rcases h with rfl|rfl <;> decide

end AtlasFrontier.Short30.LLLLLRLLLRLRLLR
