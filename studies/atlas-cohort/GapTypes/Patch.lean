import GapTypes.Single

/-! An exact rectangular patch of unequal comparisons at a transverse
corner. The result concerns actual pairs of digits in every forward copy. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

variable {a : Diagonal} {w : Word} {T E p S m j l r : Nat} {M : List Cell}
  {tip base z : Cell}

/-- Both endpoints are included. The coordinates respect the drift signs. -/
def Patch (a : Diagonal) (tip base z : Cell) :=
  a.X base ≤ a.X z ∧ a.X z ≤ a.X tip ∧ a.Y tip ≤ a.Y z ∧ a.Y z ≤ a.Y base

/-- The marks within reach are dominated by one point. If every cell from
that point to the tip is marked on the separated side, this gives all of
the discrepancies. The same lag must pass one whole lag later. -/
theorem Tail.exact_patch (c : a.Tail w T E p) (boundary : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (next : Good w (S+p*m) (p*m) (scale a.d m))
    (edge : a.Edges w S (p*m) (a.X tip) (a.Y tip))
    (extreme : ∀ v ∈ M, a.X v ≤ a.X tip → a.Y tip ≤ a.Y v →
      a.X base ≤ a.X v ∧ a.Y v ≤ a.Y base)
    (filled : ∀ v, a.Patch tip base v →
      a.idle v ∧ (orbit w T).symbols v ≠ 0 ∧ a.Q v) :
    Clash w S (p*m) (scale a.d m) j z l r ↔
      j = 0 ∧ r = 0 ∧ a.Patch tip base z ∧ (orbit w T).symbols z = l := by
  rw [c.clash_iff lo late hm next]
  constructor
  · rintro ⟨bad,rfl,rfl⟩
    have zero : j = 0 := by
      apply Classical.byContradiction
      intro h
      exact c.no_later lo late hm next (by omega) bad
    subst j
    obtain ⟨off,ink,q,x,y⟩ := (c.blocker_iff lo late hm edge).mp bad
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at x y
    obtain ⟨v,mem,vx,vy⟩ := boundary.dominates z q off ink
    obtain ⟨bx,by'⟩ := extreme v mem (by omega) (by omega)
    exact ⟨rfl,rfl,⟨by omega,x,y,by omega⟩,(c.unchanged off lo).symm⟩
  rintro ⟨rfl,rfl,h,rfl⟩
  obtain ⟨off,ink,q⟩ := filled z h
  refine ⟨(c.blocker_iff lo late hm edge).mpr ?_,c.unchanged off lo,rfl⟩
  exact ⟨off,ink,q,by simpa using h.2.1,by simpa using h.2.2.1⟩

end AtlasFrontier.LastFailure.Diagonal
