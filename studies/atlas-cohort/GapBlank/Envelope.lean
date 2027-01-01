import GapBlank.Shared
import GapTypes.Partners

/-! # Bounding a witness when the next comparison can fail

Use the marked boundary at the nonzero end of the pair. The earlier
cell can itself be blank. No assumption on the index of its copy or a
successful next comparison is needed. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

variable {a : Diagonal} {w : Word} {T E S p m j : Nat} {H L : Int}
    {M : List Cell} {z : Cell}

theorem Edges.copy_bounds (c : a.Tail w T E p) (late : E ≤ S) (e : a.Edges w S (p*m) H L)
    (h : InCopy w S (p*m) (scale a.d m) j z) :
    a.X z ≤ H+j*(m*a.u) ∧ L+j*(m*a.u) ≤ a.Y z := by
  obtain ⟨B,g,v,hv,rfl⟩ := h
  obtain ⟨l,r,_⟩ := g.minimal _ (a.closed L H)
    (fun i hi => ⟨(e.bounds i hi).2,(e.bounds i hi).1,c.inside _ (by omega)⟩) v hv
  rw [scaled,dx,dy,Int.natCast_mul,Int.mul_assoc]
  omega

/-- An outer bound described entirely by the base-period edges and a
predicate containing every stationary nonzero in the forward quadrant. -/
theorem Tail.envelope (c : a.Tail w T E p) (b : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) (e : a.Edges w S p H L)
    (P : Int → Int → Prop)
    (dom : ∀ v ∈ M, ∀ x y, a.X v ≤ x → y ≤ a.Y v → P x y)
    (hit : GapBlank.Witness w S p a.d m z) :
    ∃ j : Nat, a.X z ≤ H+((m-1 : Nat) : Int)*a.u+j*(m*a.u) ∧ L+j*(m*a.u) ≤ a.Y z ∧
      (P (a.X z) (a.Y z) ∨ P (a.X z+m*a.u) (a.Y z+m*a.u)) := by
  obtain ⟨j,l,r,h⟩ := hit
  have g := e.multiple (fun t ht => c.tr t (by omega)) c.pos c.positive hm
  have bd := g.copy_bounds c late h.1
  have aux {k : Nat} {v : Cell} (ink : a.Blocker w S p m k v) : P (a.X v) (a.Y v) := by
    obtain ⟨off,ne,q,_⟩ := (c.blocker_iff lo late hm g).mp ink
    obtain ⟨u,mem,x,y⟩ := b.dominates v q off ne
    exact dom u mem _ _ x y
  refine ⟨j,bd.1,bd.2,?_⟩
  rcases ((c.partners lo late hm).mp h).1 with left|right
  · exact .inl (aux left)
  have q := aux right
  rw [scaled,dx,dy] at q
  exact .inr (by simpa using q)

end AtlasFrontier.LastFailure.Diagonal
