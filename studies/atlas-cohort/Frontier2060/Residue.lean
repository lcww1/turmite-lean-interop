import Frontier1662.Residue
import Frontier2060.Comparisons
import Frontier2060

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through2060
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets fewer_visits)
open Through876 (Comparison)
open Through1662 (phaseLimit sharp agrees_iff shifts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 19 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 15 ∧
    comparisons.countP (fun c => !c.accepts) = 3 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + Through1296.comparisons.length +
      Through1662.comparisons.length + comparisons.length = 286 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1296.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1662.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 170 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      Through1296.comparisons.countP (fun c => !c.accepts) +
      Through1662.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 47 := by
  obtain ⟨a,b,c⟩ := Through1662.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 148 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 71 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 15 ∧
    comparisons.countP (fun c => (lineOffsets c).isEmpty) = 3 ∧
    comparisons.all (fun c =>
      decide (c.row.minimum < c.minimum) == (exactOffsets c != lineOffsets c)) = true :=
  by decide +kernel

def limits := rows.flatMap fun r =>
  let w := ant r.band
  (shifts w).map (phaseLimit w)

theorem checked_limits :
    rows.all (fun r =>
      let w := ant r.band
      (shifts w).all fun a => sharp w a (phaseLimit w a)) = true :=
  by decide +kernel

/-- Every entry in the table applies beyond the finite search range. -/
theorem all_visits {r : Record} (hr : r ∈ rows) {a : Nat}
    (pos : 0 < a) (lt : a < (ant r.band).turns.length) (m : Nat) :
    Agrees (ant r.band) m a ↔ m ≤ phaseLimit (ant r.band) a := by
  have ha : a ∈ shifts (ant r.band) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true pos⟩
  have h := List.all_eq_true.mp checked_limits r hr
  exact agrees_iff (List.all_eq_true.mp h a ha) m

theorem distribution :
    limits.length = 281 ∧
    (List.range 7).map (fun n => limits.count n) =
      [124,61,62,15,12,4,3] ∧
    limits.all (fun k => k ≤ 6) = true := by decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LLLRLLRRLRLLRLLL

/-- The only row whose minimum already reaches its last viable visit. -/
theorem critical :
    (comparisons.filter fun c => !rotationTest (ant c.row.band) (c.row.minimum+1)).map (fun c => c.row.spelling) =
      [lineLLLRLLRRLRLLRLLL.row.spelling] := by decide +kernel

/-- The lines x+y = 708 and 742 each have three occupied classes.
Their smallest whole-line count of nine discards every alternative. -/
theorem line_split :
    let c := lineLLLRLLRRLRLLRLLL
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    c ∈ comparisons ∧ c.row.period = 1776 ∧ band.drift = (6,-6) ∧
    c.row.minimum = 3 ∧ c.minimum = 9 ∧
    (List.range 6).map (fun (i : Nat) => keys.count ((i : Int), 708-(i : Int))) = [0,3,0,3,0,3] ∧
    (List.range 6).map (fun (i : Nat) => keys.count ((i : Int), 742-(i : Int))) = [3,0,3,0,3,0] ∧
    exactOffsets c = [13,14,15] ∧ lineOffsets c = [] := by
  refine ⟨?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 3 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

end Example
end AtlasFrontier.Short.Through2060
