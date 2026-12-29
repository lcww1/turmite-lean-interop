import Cohort.Totals
import Cohort.Traces
import Cohort.Control

/-! The prefix census and the separately certified rigid control. -/

namespace AtlasCohort

/-- The out-of-cohort check exercises the opposite branch on a primitive word. -/
theorem control_check : Control.row.primitive = true ∧ Control.row.flex = false ∧
    Control.row.m = 2 ∧ Control.row.p = 196 ∧ Control.row.v = (-2,-2) ∧
    ¬ Control.row.Flexible ∧ Control.row ∉ cohort := by
  have no : Control.row.flex = false := by decide +kernel
  refine ⟨by decide +kernel,no,rfl,rfl,rfl,?_,?_⟩
  · rw [← Control.row.flex_iff Control.geometry,no]
    decide
  · intro mem
    have yes := List.all_eq_true.mp tests _ mem
    exact Bool.noConfusion (yes.symm.trans no)

end AtlasCohort
