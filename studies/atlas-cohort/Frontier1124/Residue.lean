import Frontier876.Residue
import Frontier1124.Comparisons
import Frontier1124

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through1124
open TurmiteInterop TurmiteInterop.Itinerary
open Through876 (Comparison lineBlock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 35 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 24 ∧
    comparisons.countP (fun c => !c.accepts) = 13 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + comparisons.length = 212 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 130 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 36 := by
  obtain ⟨a,b,c⟩ := Through876.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

namespace Example
open TurmiteLean.Highways.Frontier.LLLLRLLLLLRLLLRR

/-- On x+y = 296 only three of the four possible classes are occupied. -/
theorem line_split :
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    keys.count (0,296) = 4 ∧ keys.count (1,295) = 2 ∧
    keys.count (2,294) = 4 ∧ keys.count (3,293) = 0 ∧
    (lineBlock lineLLLLRLLLLLRLLLRR.row).count (-1184,0) = 10 ∧
    rotationTest (ant band) 2 = true ∧ rotationTest (ant band) 10 = false :=
  by decide +kernel

end Example
end AtlasFrontier.Short.Through1124
