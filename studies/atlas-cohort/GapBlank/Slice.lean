import GapBlank.Envelope

/-! A test for one *physical* witness on a diagonal translating tail.
It uses the two extreme coordinates of the base hull and the two
entrance phases. The nonzero end of a mismatch can be the partner. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T E S p m : Nat} {H L : Int} {z : Cell}

theorem Tail.witness_edges (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) (e : a.Edges w S p H L) :
    GapBlank.Witness w S p a.d m z ↔
      a.idle z ∧ a.Q z ∧ a.Reached (H+((m-1:Nat):Int)*a.u) L m z ∧
      (orbit w T).symbols z ≠ (orbit w T).symbols (shift a.d m z) := by
  have g := e.multiple (fun t ht => c.tr t (by omega)) c.pos c.positive hm
  constructor
  · rintro ⟨j,l,r,bad⟩
    obtain ⟨side,rfl,rfl,ne⟩ := (c.partners lo late hm).mp bad
    rw [scaled,Nat.one_mul] at ne
    have idle : a.idle z := by
      rcases side with h|h
      · exact h.1
      simpa only [scaled,line] using h.1
    refine ⟨idle,?_,⟨j,g.copy_bounds c late bad.1⟩,ne⟩
    obtain ⟨B,h,v,hv,rfl⟩ := bad.1
    have b := h.minimal _ (a.closed L (H+((m-1:Nat):Int)*a.u))
      (fun i hi => ⟨(g.bounds i hi).2,(g.bounds i hi).1,c.inside _ (by omega)⟩) v hv
    rw [scaled]
    exact a.forward c.pos b.2.2 _
  rintro ⟨off,q,⟨j,x,y⟩,diff⟩
  refine ⟨j,(orbit w T).symbols z,(orbit w T).symbols (shift a.d m z),(c.partners lo late hm).mpr ?_⟩
  rw [scaled,Nat.one_mul]
  refine ⟨?_,rfl,rfl,diff⟩
  by_cases ink : (orbit w T).symbols z = 0
  · right
    rw [c.blocker_iff lo late hm g,line,dx,dy]
    refine ⟨off,fun eq => diff (ink.trans eq.symm),a.forward c.pos q m,?_,?_⟩ <;>
      simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] <;> omega
  exact .inl ((c.blocker_iff lo late hm g).mpr ⟨off,ink,q,x,y⟩)

/-- The last possible copy yields a direct inequality on each row. -/
theorem reaches_floor (pos : 0 < a.u) (hm : 0 < m) :
    a.Reached H L m z ↔
    L ≤ a.Y z ∧ a.X z ≤ H+((a.Y z-L)/(m*a.u))*(m*a.u) := by
  have stride : 0 < (m:Int)*a.u := Int.mul_pos (by omega) pos
  rw [← reaches_iff pos hm,reaches]
  simp only [decide_eq_true_eq,Int.le_ediv_iff_mul_le stride,Int.zero_mul]
  omega

end AtlasFrontier.LastFailure.Diagonal
