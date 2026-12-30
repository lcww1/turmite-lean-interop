import GapTypes.Single
import GapTypes.Slide

/-! Compare different lag multiples at different starts. In oriented
coordinates the high edge follows the last period and the low edge the
first. The corner can therefore move by a vector other than the drift. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T S E p m : Nat} {H L H' L' : Int}
    {z z' : Cell}

theorem Edges.unique (old : a.Edges w S p H L) (new : a.Edges w S p H' L') :
    H = H' ∧ L = L' := by
  obtain ⟨i,hi,xi⟩ := old.right
  obtain ⟨j,hj,yj⟩ := old.floor
  obtain ⟨k,hk,xk⟩ := new.right
  obtain ⟨n,hn,yn⟩ := new.floor
  have := new.bounds _ hi
  have := new.bounds _ hj
  have := old.bounds _ hk
  have := old.bounds _ hn
  omega

namespace Tail
variable (c : a.Tail w T E p)
include c

/-- Advance the start k periods and add n periods to the lag.
H and L are physical extrema in the chosen oriented coordinates.
This operation moves H by (k+n) strides and L by k strides. -/
theorem offset (lo : T ≤ S) (hm : 0 < m) (k n : Nat) :
    a.Edges w S (p*m) H L ↔
      a.Edges w (S+p*k) (p*(m+n)) (H+(k+n : Nat)*a.u) (L+k*a.u) := by
  obtain ⟨B,b⟩ := hull_exists w S c.positive
  have e := edges (a:=a) c.positive b
  have f := e.multiple (fun t ht => c.tr t (by omega)) c.pos c.positive hm
  have h := (e.later (fun t ht => c.tr t (by omega)) k).multiple
    (fun t ht => c.tr t (by omega)) c.pos c.positive (show 0 < m+n by omega)
  rw [show m+n-1 = m-1+n by omega,Int.natCast_add,Int.add_mul] at h
  rw [Int.natCast_add,Int.add_mul]
  constructor
  · intro old
    obtain ⟨x,y⟩ := old.unique f
    rw [x,y]
    rw [Int.add_assoc,Int.add_left_comm (((m-1 : Nat):Int)*a.u)]
    rwa [Int.add_assoc] at h
  · intro new
    obtain ⟨x,y⟩ := new.unique h
    rw [show H = a.high B + ((m-1 : Nat) : Int)*a.u by omega,
        show L = a.low B by omega]
    exact f

/-- Transfer coverage for two stationary, nonzero sites. Their colours
need not be equal. This concerns the original box only. -/
theorem offset_blocker (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) (k n : Nat)
    (x : a.X z' = a.X z + (k+n : Nat)*a.u) (y : a.Y z' = a.Y z + k*a.u)
    (off : a.idle z) (ink : (orbit w T).symbols z ≠ 0)
    (off' : a.idle z') (ink' : (orbit w T).symbols z' ≠ 0)
    (q : a.Q z) (q' : a.Q z') :
    a.Blocker w S p m 0 z ↔ a.Blocker w (S+p*k) p (m+n) 0 z' := by
  obtain ⟨A,h⟩ := hull_exists w S (Nat.mul_pos c.positive hm)
  have e := edges (a:=a) (Nat.mul_pos c.positive hm) h
  have f := (c.offset lo hm k n).mp e
  rw [c.blocker_iff lo late hm e,c.blocker_iff (by omega) (by omega) (by omega) f]
  simp only [off,q,off',q',true_and,Int.natCast_zero,Int.zero_mul,Int.add_zero,x,y]
  omega

/-- Each physical site can block the original box on at most one interval
of starts at a fixed lag. The same is true separately for each copy. -/
theorem convex {i j t : Nat} (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (le : S ≤ i) (hi : i ≤ t)
    (start : a.Blocker w S p m j z) (stop : a.Blocker w t p m j z) :
    a.Blocker w i p m j z := by
  have mono {s u : Nat} {x y x' y' : Int} (early : T ≤ s) (order : s ≤ u)
      (left : a.Edges w s (p*m) x y) (right : a.Edges w u (p*m) x' y') :
      x ≤ x' ∧ y ≤ y' := by
    induction order generalizing x' y' with
    | refl => obtain ⟨rfl,rfl⟩ := left.unique right; exact ⟨by omega,by omega⟩
    | @step r h ih =>
      obtain ⟨A,b⟩ := hull_exists w r (Nat.mul_pos c.positive hm)
      have e := edges (a:=a) (Nat.mul_pos c.positive hm) b
      have := ih e
      have := c.monotone (Nat.le_trans early h) hm e right
      omega
  have hp := Nat.mul_pos c.positive hm
  obtain ⟨A,b⟩ := hull_exists w S hp
  obtain ⟨B,d⟩ := hull_exists w i hp
  obtain ⟨C,f⟩ := hull_exists w t hp
  have u := edges (a:=a) hp b
  have v := edges (a:=a) hp d
  have r := edges (a:=a) hp f
  have := mono lo le u v
  have := mono (by omega) hi v r
  obtain ⟨off,nz,q,x,_⟩ := (c.blocker_iff lo late hm u).mp start
  obtain ⟨_,_,_,_,y⟩ := (c.blocker_iff (by omega) (by omega) hm r).mp stop
  exact (c.blocker_iff (by omega) (by omega) hm v).mpr ⟨off,nz,q,by omega,by omega⟩

end Tail
end AtlasFrontier.LastFailure.Diagonal
