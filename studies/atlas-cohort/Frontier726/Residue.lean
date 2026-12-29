import Frontier576.Residue
import Frontier726.Comparisons
import Frontier726

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 55 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 33 ∧
    comparisons.countP (fun c => !c.accepts) = 2 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem both_checks (c : Comparison) :
    checkMinimum ((departures c.row.band c.row.period c.row.start).reverse.map
      (driftKey c.row.band.drift)) c.row.minimum = true ∧
    checkMinimum (lineBlock c.row) c.minimum = true :=
  ⟨c.row.proof.count,c.check⟩

theorem combined_lines :
    Through576.comparisons.length + comparisons.length = 132 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 83 ∧
    Through576.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 14 := by
  obtain ⟨a,_,b,c,_⟩ := Through576.line_counts
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

end AtlasFrontier.Short.Through726
