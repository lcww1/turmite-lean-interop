import GapTypes.Power

/-! Keep the physical cell and the exact translated copy. The finite
dominance list is a search aid. The predicate below has no list input. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T S E p m j : Nat} {H L : Int} {z : Cell}

/-- Nonzero at the start, strictly beyond the path's diagonal bound,
and in copy j of the smallest box covering the departures. -/
def Blocker (a : Diagonal) (w : Word) (S p m j : Nat) (z : Cell) :=
  a.idle z ∧ (orbit w S).symbols z ≠ 0 ∧
  ∃ V, Hull w S (p*m) V ∧ ∃ v, V.Inside v ∧ shift (scale a.d m) j v = z

/-- Resolving the sweep into individual copies loses no information. -/
theorem Tail.blocker_iff (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) (e : a.Edges w S (p*m) H L) :
    a.Blocker w S p m j z ↔ a.idle z ∧ (orbit w T).symbols z ≠ 0 ∧ a.Q z ∧
      a.X z ≤ H+j*(m*a.u) ∧ L+j*(m*a.u) ≤ a.Y z := by
  constructor
  · rintro ⟨off,ink,V,h,v,hv,rfl⟩
    rw [c.unchanged off lo] at ink
    refine ⟨off,ink,?_⟩
    obtain ⟨l,r,q⟩ := h.minimal _ (a.closed L H)
      (fun i hi => ⟨(e.bounds i hi).2,(e.bounds i hi).1,c.inside _ (by omega)⟩) v hv
    rw [scaled]
    refine ⟨a.forward c.pos q _,?_⟩
    rw [dx,dy,Int.natCast_mul,Int.mul_assoc]
    omega
  rintro ⟨off,ink,_,hx,hy⟩
  obtain ⟨V,h⟩ := hull_exists w S (Nat.mul_pos c.positive hm)
  obtain ⟨i,hi,x⟩ := e.right
  obtain ⟨n,hn,y⟩ := e.floor
  let v := back a.d (j*m) z
  have eq : shift a.d (j*m) v = z := shift_back _ _ _
  have idle : a.idle v := (a.line _ _).mp (by rwa [eq])
  have x1 := a.dx (j*m) v
  have y1 := a.dy (j*m) v
  rw [eq,Int.natCast_mul,Int.mul_assoc] at x1 y1
  refine ⟨off,by rwa [c.unchanged off lo],V,h,v,?_,by rw [scaled,eq]⟩
  exact a.between (h.cover i hi) (h.cover n hn)
    (c.never _ (by omega)) (c.never _ (by omega)) idle (by omega) (by omega)

end AtlasFrontier.LastFailure.Diagonal
