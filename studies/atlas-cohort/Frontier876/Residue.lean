import Frontier726.Residue
import Frontier876.Comparisons
import Frontier876

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 45 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 23 ∧
    comparisons.countP (fun c => !c.accepts) = 9 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem both_checks (c : Comparison) :
    checkMinimum ((departures c.row.band c.row.period c.row.start).reverse.map
      (driftKey c.row.band.drift)) c.row.minimum = true ∧
    checkMinimum (lineBlock c.row) c.minimum = true :=
  ⟨c.row.proof.count,c.check⟩

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length + comparisons.length = 177 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 106 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 23 := by
  obtain ⟨a,b,c⟩ := Through726.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

end AtlasFrontier.Short.Through876
