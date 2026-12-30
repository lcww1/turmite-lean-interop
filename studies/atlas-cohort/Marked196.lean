import Marked196.Reasons
import Marked196.Contrast

/-! Two limits on extending the marked-corner inverse from period 98. -/
namespace AtlasFrontier.Short30.LLLLLRLLLRLRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

/-- The longer gap begins at a marked corner that was safely omitted
from the dominance list. A second point dominates it. -/
theorem omitted :
    Gap (Pass 4) 86451 86540 ∧ Ink 4 89 (-8,28) 5 ∧ (-8,28) ∉ marks := by
  refine ⟨(gaps _ _ (by decide)).mpr (by decide),?_,by decide⟩
  rw [corner_iff _ _ (by decide) (by decide)]
  exact ⟨contacts[1],List.getElem_mem _,⟨rfl,by decide⟩,rfl,rfl⟩

/-- The same physical marked corner explains the entire short gap and
56 starts strictly inside the long one. -/
theorem shared :
    (∀ i, 411 ≤ i → i < 423 → Ink 3 i (-7,30) 4) ∧
    (∀ i, 229 ≤ i → i < 285 → Ink 4 i (-7,30) 4) := by
  constructor
  · intro i lo hi
    rw [corner_iff _ _ (by decide) (by exact Nat.le_trans (show waitFor 3 ≤ 411 by decide) lo)]
    exact ⟨contacts[0],List.getElem_mem _,⟨rfl,lo,hi⟩,rfl,rfl⟩
  intro i lo hi
  rw [corner_iff _ _ (by decide) (by exact Nat.le_trans (show waitFor 4 ≤ 229 by decide) lo)]
  exact ⟨contacts[4],List.getElem_mem _,⟨rfl,lo,hi⟩,rfl,rfl⟩

/-- At the first possible rectangle time for the shortest lag, the
13-period test fails despite a blank southeast corner. The initial
wait condition in marked_iff is essential. -/
theorem early :
    Pass 1 86484 ∧ ¬ Pass 13 86484 ∧ axis.AtCorner band.word 86484 (196*13) (9,28) 0 ∧
    ¬ ∃ z c, Ink 13 33 z c := by
  have e : axis.Edges band.word 86484 (196*13) (axis.X (9,28)) (axis.Y (9,28)) := by
    have h := solver.hulls plan[3] (List.getElem_mem _) 33 (by decide) (by decide)
    exact (Diagonal.edges (a:=axis) (by decide) h).multiple
      (fun t ht => solver.tail.tr t (by omega)) solver.tail.pos (by decide) (by decide)
  have off : axis.idle (9,28) := by decide
  have empty : (orbit band.word 86484).symbols (9,28) = 0 := by
    rw [solver.tail.unchanged off (by decide),(Comparison.state_at seg86451).2.2]
    decide +kernel
  refine ⟨first 1 (by decide),?_,⟨e,off,empty⟩,?_⟩
  · rw [exact_schedule _ _ (by decide)]
    decide
  rintro ⟨z,c,⟨edge,_,eq⟩,nz⟩
  have id := unique edge e
  subst z
  exact nz (eq.symm.trans empty)

end AtlasFrontier.Short30.LLLLLRLLLRLRLLR
