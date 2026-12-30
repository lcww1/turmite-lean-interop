import GapTypes.Blocker

/-! The index of a physical blocker in the translated sweep counts how
many full lags later it reaches copy zero. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

namespace Tail
variable {a : Diagonal} {w : Word} {T S E p m : Nat} {M : List Cell}
    (c : a.Tail w T E p)
include c

/-- Advancing the start by k proposed lags subtracts k from the copy
index. The cell itself is fixed, including its nonzero symbol. -/
theorem transfer (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) (k j : Nat) (z : Cell) :
    a.Blocker w S p m (k+j) z ↔ a.Blocker w (S+p*m*k) p m j z := by
  obtain ⟨B,h⟩ := hull_exists w S c.positive
  have e := edges (a:=a) c.positive h
  have f := e.multiple (fun t ht => c.tr t (by omega)) c.pos c.positive hm
  have g := (e.later (fun t ht => c.tr t (by omega)) (m*k)).multiple
    (fun t ht => c.tr t (by omega)) c.pos c.positive hm
  rw [Nat.mul_assoc p m k,c.blocker_iff lo late hm f,
    c.blocker_iff (by omega) (by omega) hm g]
  rw [Int.natCast_add,Int.add_mul,Int.natCast_mul,
    Int.mul_comm (m:Int) (k:Int),Int.mul_assoc (k:Int) (m:Int) a.u]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- At a certified start, failure is equivalent to an actual stationary
nonzero cell in some tight copy. No particular dominance list occurs in
the conclusion. -/
theorem failure_iff (boundary : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) :
    ¬ Good w S (p*m) (scale a.d m) ↔ ∃ j z, a.Blocker w S p m j z := by
  obtain ⟨V,h⟩ := hull_exists w S (Nat.mul_pos c.positive hm)
  have e := edges (a:=a) (Nat.mul_pos c.positive hm) h
  constructor
  · rw [c.powered boundary lo late hm e,Classical.not_not]
    rintro ⟨z,mem,j,x,y⟩
    obtain ⟨off,nz⟩ := boundary.marked z mem
    refine ⟨j,z,(c.blocker_iff lo late hm e).mpr ⟨off,nz,?_,x,y⟩⟩
    obtain ⟨i,_,low⟩ := e.floor
    have q := c.inside (S+i) (by omega)
    have bound := c.never (S+i) (by omega)
    have stride := Int.mul_nonneg (show (0:Int) ≤ j by omega)
      (Int.mul_nonneg (show (0:Int) ≤ m by omega) (Int.le_of_lt c.pos))
    unfold Q at q ⊢
    unfold idle at off bound
    omega
  rintro ⟨j,z,off,nz,U,hu,v,hv,rfl⟩ ⟨B,b⟩
  rw [c.unchanged off lo] at nz
  exact nz (c.absent lo b off ⟨v,j,hu.minimal _ (panel_closed _) b.inside _ hv,rfl⟩)

/-- One pass exactly k lags ahead rules out every blocking copy from k
onward. Conversely every such failure has a witness that far out. -/
theorem cutoff (boundary : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) (k : Nat) :
    Good w (S+p*m*k) (p*m) (scale a.d m) ↔
      ∀ j, k ≤ j → ∀ z, ¬ a.Blocker w S p m j z := by
  constructor
  · intro yes j le z bad
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    exact (c.failure_iff boundary (by omega) (by omega) hm).mpr
      ⟨i,z,(c.transfer lo late hm k i z).mp bad⟩ yes
  intro none
  apply Classical.byContradiction
  intro no
  obtain ⟨i,z,h⟩ := (c.failure_iff boundary (by omega) (by omega) hm).mp no
  exact none (k+i) (by omega) z ((c.transfer lo late hm k i z).mpr h)

end Tail
end AtlasFrontier.LastFailure.Diagonal
