import Opposite.NorthSchedule
import Opposite.SouthSchedule

/-! Physical witnesses. Each interval has one and only one failing
comparison, counted with its index in the forward sweep. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary (scale)
open LastFailure Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit

namespace LastFailure.Diagonal
variable {a : Diagonal} {w : Word} {T wait p : Nat} {M : List Cell}
    {plan : List Profile}

/-- A single departure profile determines two extreme edges for every
larger lag and every later cycle at the same residue. -/
theorem Solver.profile_edges (s : a.Solver w T wait p M plan)
    {i k m : Nat} {g : Profile} (hm : 0 < m) (mem : g ∈ plan)
    (lo : g.lo ≤ i) (hi : i < g.stop) :
    a.Edges w (T+i+p*k) (p*m)
      (a.high g.box+k*a.u+((m-1:Nat):Int)*a.u) (a.low g.box+k*a.u) := by
  have h := s.hulls g mem i lo hi
  have e := (edges (a:=a) s.phase.positive h).later
    (fun t ht => s.tail.tr t (by omega)) k
  exact e.multiple (fun t ht => s.tail.tr t (by omega)) s.tail.pos s.tail.positive hm

/-- The three edge positions, the surrounding successes, and the physical
comparison at *every* interrupted start. Times are absolute, B is excluded. -/
structure Window (a : Diagonal) (w : Word) (p m A B : Nat) (z : Cell) (digit : Nat) : Prop where
  length : A < B
  enters : a.Edges w (A-1) (p*m) (a.X z-1) (a.Y z)
  leaves : a.Edges w B (p*m) (a.X z) (a.Y z+1)
  before : Good w (A-1) (p*m) (scale a.d m)
  after : Good w B (p*m) (scale a.d m)
  corner : ∀ S, A ≤ S → S < B → a.AtCorner w S (p*m) z digit
  only : ∀ S, A ≤ S → S < B → ∀ j x l r, Clash w S (p*m) (scale a.d m) j x l r ↔
    j = 0 ∧ x = z ∧ l = digit ∧ r = 0

end LastFailure.Diagonal
namespace Short18.LLLLLRRRLLL

theorem window3 : axis.Window band.word 136 3 143517 143541 (-30,14) 1 := by
  constructor
  · decide
  · exact solver.profile_edges (i:=24) (k:=1) (m:=3) (g:=plan[0])
      (by decide) (List.getElem_mem _) (by decide) (by decide)
  · exact solver.profile_edges (i:=49) (k:=1) (m:=3) (g:=plan[3])
      (by decide) (List.getElem_mem _) (by decide) (by decide)
  · exact (exact_schedule 3 _ (by decide)).mpr (by decide)
  · exact (exact_schedule 3 _ (by decide)).mpr (by decide)
  · intro S lo hi
    have e := (located (m:=3) (i:=S-143356) (r:=contacts[0]) (List.getElem_mem _)
      (by simp [contacts,Diagonal.Contact.Covers]; omega)).1
    rw [show 143356+(S-143356) = S by omega] at e
    exact e
  · intro S lo hi j z l r
    have e := discrepancies 3 (S-143356) j z l r (by decide) (by simp [waitFor]; omega)
    rw [show 143356+(S-143356) = S by omega] at e
    change Clash band.word S _ (scale (-2,2) 3) j z l r ↔ _
    rw [e]
    simp [contacts,Diagonal.Contact.Covers,show 161 ≤ S-143356 by omega,
      show S-143356 < 185 by omega]
    grind

theorem window4 : axis.Window band.word 136 4 143653 143677 (-32,18) 1 := by
  constructor
  · decide
  · exact solver.profile_edges (i:=24) (k:=2) (m:=4) (g:=plan[0])
      (by decide) (List.getElem_mem _) (by decide) (by decide)
  · exact solver.profile_edges (i:=49) (k:=2) (m:=4) (g:=plan[3])
      (by decide) (List.getElem_mem _) (by decide) (by decide)
  · exact (exact_schedule 4 _ (by decide)).mpr (by decide)
  · exact (exact_schedule 4 _ (by decide)).mpr (by decide)
  · intro S lo hi
    have e := (located (m:=4) (i:=S-143356) (r:=contacts[1]) (List.getElem_mem _)
      (by simp [contacts,Diagonal.Contact.Covers]; omega)).1
    rw [show 143356+(S-143356) = S by omega] at e
    exact e
  · intro S lo hi j z l r
    have e := discrepancies 4 (S-143356) j z l r (by decide) (by simp [waitFor]; omega)
    rw [show 143356+(S-143356) = S by omega] at e
    change Clash band.word S _ (scale (-2,2) 4) j z l r ↔ _
    rw [e]
    simp [contacts,Diagonal.Contact.Covers,show 297 ≤ S-143356 by omega,
      show S-143356 < 321 by omega]
    grind

end Short18.LLLLLRRRLLL

namespace Short18.LLRLRRLLLLLLRL

theorem window15 : axis.Window band.word 260 15 165804 165850 (-42,66) 2 := by
  constructor
  · decide
  · exact solver.profile_edges (i:=209) (k:=1) (m:=15) (g:=plan[4])
      (by decide) (List.getElem_mem _) (by decide) (by decide)
  · exact solver.profile_edges (i:=256) (k:=1) (m:=15) (g:=plan[6])
      (by decide) (List.getElem_mem _) (by decide) (by decide)
  · exact (exact_schedule 15 _ (by decide)).mpr (by decide)
  · exact (exact_schedule 15 _ (by decide)).mpr (by decide)
  · intro S lo hi
    have e := (located (m:=15) (i:=S-165334) (r:=contacts[0]) (List.getElem_mem _)
      (by simp [contacts,Diagonal.Contact.Covers]; omega)).1
    rw [show 165334+(S-165334) = S by omega] at e
    exact e
  · intro S lo hi j z l r
    have e := discrepancies 15 (S-165334) j z l r (by decide) (by simp [waitFor]; omega)
    rw [show 165334+(S-165334) = S by omega] at e
    change Clash band.word S _ (scale (-2,2) 15) j z l r ↔ _
    rw [e]
    simp [contacts,Diagonal.Contact.Covers,show 470 ≤ S-165334 by omega,
      show S-165334 < 516 by omega]
    grind

end Short18.LLRLRRLLLLLLRL

end AtlasFrontier
