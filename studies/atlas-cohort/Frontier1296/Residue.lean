import Frontier1124.Residue
import Frontier1296.Threshold
import Frontier1296.Comparisons
import Frontier1296

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through1296
open TurmiteInterop TurmiteInterop.Itinerary
open Through876 (Comparison lineBlock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 31 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 12 ∧
    comparisons.countP (fun c => !c.accepts) = 5 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + comparisons.length = 243 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 142 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 41 := by
  obtain ⟨a,b,c⟩ := Through1124.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 218 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 140 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 12 ∧
    comparisons.countP (fun c => (lineOffsets c).isEmpty) = 5 ∧
    comparisons.countP (fun c => (exactOffsets c).length == 1) = 1 ∧
    comparisons.countP (fun c => !rotationTest (ant c.row.band) (c.row.minimum+1)) = 1 :=
  by decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LLLLLLLLLRLLLLRR

/-- At y-x = 57 the two occupied classes each have eight departures.
The least whole-line count occurs on a different line, y-x = 79. -/
theorem line_split :
    let c := lineLLLLLLLLLRLLLLRR
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    c ∈ comparisons ∧ c.row.period = 1296 ∧ band.drift = (2,2) ∧
    c.row.minimum = 8 ∧ c.minimum = 9 ∧
    keys.count (0,57) = 8 ∧ keys.count (1,58) = 8 ∧
    (lineBlock c.row).count (114,0) = 16 ∧
    keys.count (0,79) = 9 ∧ keys.count (1,80) = 0 ∧
    (lineBlock c.row).count (158,0) = 9 ∧
    exactOffsets c = [1] ∧ lineOffsets c = [] := by
  refine ⟨List.mem_cons_self, ?_⟩
  decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 8 :=
  rotation_threshold (by decide +kernel) (by decide +kernel) m

end Example
end AtlasFrontier.Short.Through1296
