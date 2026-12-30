import WrapCases.Crossing

/-! The final slide is determined by two cell tests one period earlier.
No census, profile table or change-count assumption is used. -/
namespace AtlasFrontier.WrapCases
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure LastFailure.Edges Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {p t : Nat} {U V : Panel} {d : Cell}

/-- Consecutive tight windows agree precisely when both the dropped and
the appended cell fit in the opposite window. No translation is needed. -/
theorem slide_equal (hp : 0 < p) (u : Hull w t p U) (v : Hull w (t+1) p V) :
    U = V ↔ V.Inside (orbit w t).cell ∧ U.Inside (orbit w (t+p)).cell := by
  constructor
  · rintro rfl
    refine ⟨u.cover 0 hp,?_⟩
    rw [show t+p = t+1+(p-1) by omega]
    exact v.cover _ (by omega)
  · rintro ⟨left,right⟩
    refine panel_equal (u.cover 0 hp) ?_ ?_
    · apply u.minimal _ (panel_closed _)
      rintro (_|i) hi
      · exact left
      rw [show t+i.succ = t+1+i by omega]
      exact v.cover _ (by omega)
    · apply v.minimal _ (panel_closed _)
      intro i hi
      rw [Nat.add_assoc]
      by_cases last : 1+i = p
      · rw [last]; exact right
      exact u.cover _ (by omega)

/-- Suppose observations translate from t+1. Test the slide from the
last offset of that period to the next period using the two windows at
t and t+1. A single failed containment moves one edge. Two move both. -/
theorem wrap_test (hp : 0 < p) (ev : Translation.Events w d p (t+1))
    (u : Hull w t p U) (v : Hull w (t+1) p V)
    {A B : Panel} (a : Hull w (t+p) p A) (b : Hull w (t+p+1) p B) :
    (A = B ↔ V.Inside (orbit w t).cell ∧ U.Inside (orbit w (t+p)).cell) ∧
    (joint w p (t+p) A B = 1 ↔
      ¬ V.Inside (orbit w t).cell ∧ ¬ U.Inside (orbit w (t+p)).cell) := by
  have tr : Translation.Positions w d p t := by
    intro i le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact predecessor_position ev
    · exact congrArg Reading.cell (ev _ lt)
  have last : B = Edges.moved d V := by
    rw [Nat.add_right_comm] at b
    exact periodic hp (fun i hi => tr i (by omega)) v b
  have inside (W : Panel) (z : Cell) :
      (Edges.moved d W).Inside (shift d 1 z) ↔ W.Inside z := by
    simp only [Panel.Inside,Edges.moved,shift,Int.natCast_one,Int.one_mul]
    omega
  rw [slide_equal hp a b,joint,periodic hp tr u a,last,tr (t+p) (by omega),tr t (Nat.le_refl _)]
  simp [inside]

end AtlasFrontier.WrapCases
