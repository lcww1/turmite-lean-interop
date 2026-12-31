import GapTypes.Power

namespace AtlasFrontier.LastFailure.Diagonal.Tail
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

/-- A single period with low edge L bounds every future departure, since
the oriented displacement is positive. -/
theorem later_floor {a : Diagonal} {w : Word} {T E S p : Nat} {H L : Int}
    (tail : a.Tail w T E p) (lo : T ≤ S) (edge : a.Edges w S p H L)
    (t : Nat) (ht : S ≤ t) : L ≤ a.Y (orbit w t).cell := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
  have b := ((edge.later (fun u hu => tail.tr u (by omega)) (i/p)).bounds
    (i%p) (Nat.mod_lt _ tail.positive)).2
  rw [Nat.add_assoc,Nat.add_comm (p*(i/p)),Nat.mod_add_div] at b
  have nonneg := Int.mul_nonneg (Int.natCast_nonneg (i/p)) (Int.le_of_lt tail.pos)
  omega

/-- When one low edge clears all extremal marks, every positive multiple
passes forever. No further phase table is needed. -/
theorem all_after {a : Diagonal} {w : Word} {T E S p : Nat} {H L : Int} {M : List Cell}
    (tail : a.Tail w T E p) (boundary : a.Boundary w T M) (lo : T ≤ S) (late : E ≤ S)
    (edge : a.Edges w S p H L) (past : ∀ z ∈ M, a.Y z < L)
    {F m : Nat} (hf : S ≤ F) (hm : 0 < m) :
    Good w F (p*m) (scale a.d m) := by
  obtain ⟨B,b⟩ := hull_exists w F (Nat.mul_pos tail.positive hm)
  have e := Diagonal.edges (a:=a) (Nat.mul_pos tail.positive hm) b
  rw [tail.powered boundary (by omega) (by omega) hm e]
  rintro ⟨z,mem,j,_,h⟩
  obtain ⟨i,_,y⟩ := e.floor
  have low := later_floor tail lo edge (F+i) (by omega)
  have pos := Int.mul_nonneg (Int.natCast_nonneg j)
    (Int.mul_nonneg (Int.natCast_nonneg m) (Int.le_of_lt tail.pos))
  have lt := past z mem
  omega

end AtlasFrontier.LastFailure.Diagonal.Tail
