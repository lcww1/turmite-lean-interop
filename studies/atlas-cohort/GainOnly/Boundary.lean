import WrapCases.Gain
import WrapCases.Boundary

/-! A two-cell test at the proposed entrance. Only the first and last
tight windows of the observed track are needed. -/
namespace AtlasFrontier.GainOnly
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure LastFailure.Edges Rectangle LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- With observation clock t+1, the dropped point still fits. The
appended point sits one row above U. The same slide one period later
gains the north edge with all three other edges fixed. -/
theorem north_gain {t : Nat} (hit : Arrival (t+1))
    {U V A B : Panel} (u : Hull band.word t 204 U) (v : Hull band.word (t+1) 204 V)
    (a : Hull band.word (t+204) 204 A) (b : Hull band.word (t+204+1) 204 B) :
    (orbit band.word t).cell = (-169,95) ∧ (orbit band.word (t+204)).cell = (-171,97) ∧
    V.Inside (orbit band.word t).cell ∧ ¬ U.Inside (orbit band.word (t+204)).cell ∧
    A ≠ B ∧ joint band.word 204 (t+204) A B = 0 ∧
    U = ⟨-177,90,9,7⟩ ∧ V = ⟨-177,90,9,8⟩ ∧
    A = ⟨-179,92,9,7⟩ ∧ B = ⟨-179,92,9,8⟩ := by
  obtain ⟨walk,_,ev⟩ := evidence hit
  have twice := walk.twice ev
  have one (i : Nat) (P : Panel)
      (ok : (Profile.mk i (i+1) P).check broad 204
        (path ++ path.map (shift band.drift 1)) = true) :
      Hull band.word (t+1+i) 204 P :=
    ((Profile.sound twice ok).2.2 i (Nat.le_refl _) (Nat.lt_succ_self _)).1
  have first : V = ⟨-177,90,9,8⟩ :=
    Short38.same (by decide) v (one 0 _ (by decide +kernel))
  have last : A = ⟨-179,92,9,7⟩ := by
    apply Short38.same (by decide) a
    rw [show t+204=t+1+203 by omega]
    exact one 203 _ (by decide +kernel)
  have pos : Translation.Positions band.word band.drift 204 t := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · exact predecessor_position ev
    · exact congrArg Reading.cell (ev _ lt)
  have back := periodic (by decide) pos u a
  have next : B = Edges.moved band.drift V := by
    rw [Nat.add_right_comm] at b
    exact periodic (by decide) (fun i hi => pos i (by omega)) v b
  have incoming : (orbit band.word (t+204)).cell = (-171,97) := by
    rw [show t+204=t+1+203 by omega,← walk.2 203 (by decide +kernel)]
    decide +kernel
  have outgoing : (orbit band.word t).cell = (-169,95) := by
    rw [pos _ (Nat.le_refl _)] at incoming
    simp only [shift,show band.drift = (-2,2) by rfl,Prod.mk.injEq,Int.natCast_one,Int.one_mul] at incoming
    apply Prod.ext <;> simp only <;> omega
  have stays : V.Inside (orbit band.word t).cell := by rw [outgoing,first]; decide
  have previous : U = ⟨-177,90,9,7⟩ := by
    cases U
    rw [last] at back
    simp only [Edges.moved,band,Panel.mk.injEq] at back
    simp only [Panel.mk.injEq]
    omega
  have gain : ¬ U.Inside (orbit band.word (t+204)).cell := by rw [incoming,previous]; decide
  obtain ⟨same,both⟩ := WrapCases.wrap_test (by decide) ev u v a b
  refine ⟨outgoing,incoming,stays,gain,fun h => gain (same.mp h).2,?_,previous,first,last,?_⟩
  · have no : joint band.word 204 (t+204) A B ≠ 1 := fun h => (both.mp h).1 stays
    unfold joint at no ⊢
    split
    · next h => exact False.elim (no (ite_eq_left h))
    · rfl
  · rw [next,first]; rfl
end AtlasFrontier.GainOnly
