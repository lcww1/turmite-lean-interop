import LastFailure.Discrepancy
import GapTypes.Transfer
import GapTypes.Marked

/-! Relate stationary marks to literal field comparisons. A pass at the
next lag excludes both overlapping obstructions and incoming mismatches. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T S E p m j : Nat} {M : List Cell}
    {l r : Nat} {z u : Cell}

theorem coords (x : a.X z = a.X u) (y : a.Y z = a.Y u) : z = u := by
  have ex : a.rawX z = a.rawX u := Int.eq_of_mul_eq_mul_right (by have := a.wx_pos; omega) x
  have ey : a.rawY z = a.rawY u := Int.eq_of_mul_eq_mul_right (by have := a.wy_pos; omega) y
  unfold rawX at ex
  unfold rawY at ey
  cases hx : a.east <;> cases hy : a.north <;> cases hs : a.swap <;>
    simp [hx,hy,hs] at ex ey <;> exact Prod.ext (by omega) (by omega)

/-- At a genuine corner the extremal departures supply both quadrant bounds. -/
theorem Edges.quadrant (c : a.Tail w T E p) (late : E ≤ S)
    (e : a.Edges w S (p*m) (a.X u) (a.Y u)) : a.Q u := by
  obtain ⟨i,_,x⟩ := e.right
  obtain ⟨k,_,y⟩ := e.floor
  exact ⟨x ▸ (c.inside (S+i) (by omega)).1,y ▸ (c.inside (S+k) (by omega)).2⟩

namespace Tail
variable (c : a.Tail w T E p)
include c

/-- A pass one lag later suffices. No finite dominance list is needed. -/
theorem no_later (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (next : Good w (S+p*m) (p*m) (scale a.d m))
    (pos : 1 ≤ j) : ¬ a.Blocker w S p m j z := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le pos
  intro bad
  have b := (c.transfer lo late hm 1 i z).mp bad
  rw [Nat.mul_one] at b
  obtain ⟨off,nz,A,h,x,hx,rfl⟩ := b
  obtain ⟨B,b⟩ := next
  rw [c.unchanged off (by omega)] at nz
  exact nz (c.absent (by omega) b off
    ⟨x,i,h.minimal _ (panel_closed B) b.inside _ hx,rfl⟩)

/-- Every separated site in every copy faces a blank digit if the next
comparison passes. This includes sites shared by several copies. -/
theorem blank_ahead (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (next : Good w (S+p*m) (p*m) (scale a.d m))
    (off : a.idle z) (mem : InCopy w S (p*m) (scale a.d m) j z) :
    (orbit w (S+p*m)).symbols (shift (scale a.d m) 1 z) = 0 := by
  have idle : a.idle (shift (scale a.d m) 1 z) := by rw [scaled,line]; exact off
  rw [c.unchanged idle (by omega),← c.unchanged idle lo]
  apply Classical.byContradiction
  intro nz
  obtain ⟨A,h,x,hx,rfl⟩ := mem
  exact c.no_later lo late hm next (Nat.le_add_right 1 j)
    ⟨idle,nz,A,h,x,hx,(add_shift _ _ _ _).symm⟩

/-- A nonzero cell on the separated side need not itself be a field
disagreement before the next-lag condition holds. -/
theorem clash_iff (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (next : Good w (S+p*m) (p*m) (scale a.d m)) :
    Clash w S (p*m) (scale a.d m) j z l r ↔
      a.Blocker w S p m j z ∧ (orbit w S).symbols z = l ∧ r = 0 := by
  constructor
  · rintro ⟨mem,rfl,rfl,bad⟩
    have off : a.idle z := by
      apply Classical.byContradiction
      intro active
      obtain ⟨A,h,x,hx,rfl⟩ := mem
      have e := edges (a:=a) (Nat.mul_pos c.positive hm) h
      have loc := (e.encloses (m:=m) c.pos h (fun t ht => c.inside _ (by omega))
        ⟨x,j,hx,rfl⟩).1
      apply bad
      rw [a.scaled m 1,Nat.one_mul,c.active_match lo loc active m]
    have zero := c.blank_ahead lo late hm next off mem
    exact ⟨⟨off,fun x => bad (x.trans zero.symm),mem⟩,rfl,zero⟩
  · rintro ⟨⟨off,ink,mem⟩,rfl,rfl⟩
    exact ⟨mem,rfl,c.blank_ahead lo late hm next off mem,ink⟩

/-- If only the corner survives the two edge tests among extremal marks,
no discarded mark can survive. The statement concerns every physical site. -/
theorem sole_corner (boundary : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (next : Good w (S+p*m) (p*m) (scale a.d m))
    {phase : Nat} (contact : a.AtCorner w S (p*m) u phase) (ink : phase ≠ 0)
    (single : ∀ v ∈ M, a.X v ≤ a.X u → a.Y u ≤ a.Y v → v = u) :
    a.Blocker w S p m j z ↔ j = 0 ∧ z = u := by
  obtain ⟨edge,off,value⟩ := contact
  constructor
  · intro h
    have zero : j = 0 := by
      apply Classical.byContradiction
      intro pos
      exact c.no_later lo late hm next (by omega) h
    subst j
    obtain ⟨idle,nz,q,x,y⟩ := (c.blocker_iff lo late hm edge).mp h
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at x y
    obtain ⟨v,listed,vx,vy⟩ := boundary.dominates _ q idle nz
    have := single _ listed (by omega) (by omega)
    subst v
    exact ⟨rfl,coords (by omega : a.X z = a.X u) (by omega)⟩
  rintro ⟨rfl,rfl⟩
  apply (c.blocker_iff lo late hm edge).mpr
  rw [← c.unchanged off lo,value]
  exact ⟨off,ink,edge.quadrant c late,by simp⟩

end Tail
end AtlasFrontier.LastFailure.Diagonal
