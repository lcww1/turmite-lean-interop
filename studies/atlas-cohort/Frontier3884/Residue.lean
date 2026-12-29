import Frontier3048.Residue
import Frontier3884.Comparisons
import Frontier3884

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through3884
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets fewer_visits)
open Through876 (Comparison)
open Through1662 (phaseLimit sharp agrees_iff shifts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 11 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 8 ∧
    comparisons.countP (fun c => !c.accepts) = 4 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + Through1296.comparisons.length +
      Through1662.comparisons.length + Through2060.comparisons.length + Through3048.comparisons.length + comparisons.length = 311 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1296.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1662.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through2060.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3048.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 188 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      Through1296.comparisons.countP (fun c => !c.accepts) +
      Through1662.comparisons.countP (fun c => !c.accepts) +
      Through2060.comparisons.countP (fun c => !c.accepts) +
      Through3048.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 55 := by
  obtain ⟨a,b,c⟩ := Through3048.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 70 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 30 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 7 ∧
    comparisons.countP (fun c => (lineOffsets c).isEmpty) = 4 ∧
    comparisons.countP (fun c => decide (c.row.minimum < c.minimum) &&
      (exactOffsets c == lineOffsets c)) = 1 :=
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
    limits.length = 165 ∧
    (List.range 8).map (fun n => limits.count n) =
      [84,33,24,14,4,3,2,1] ∧
    limits.all (fun k => k ≤ 7) = true := by decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LLLLRLLLLLRLLRLR

/-- Four occupied classes along the least populated diagonal. -/
theorem line_split :
    let c := lineLLLLRLLLLLRLLRLR
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    c ∈ comparisons ∧ c.row.period = 3460 ∧ band.drift = (-18,18) ∧
    c.row.minimum = 3 ∧ c.minimum = 14 ∧
    (List.range 18).map (fun (i : Nat) => keys.count ((i:Int),306-(i:Int))) =
      [0,0,3,4,0,0,0,0,0,0,0,3,4,0,0,0,0,0] ∧
    exactOffsets c = [1,5,6,7] ∧ lineOffsets c = [] := by
  refine ⟨?_, ?_⟩
  · change lineLLLLRLLLLLRLLRLR ∈ comparisons
    unfold comparisons
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 7 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

/-- Coarsening can increase the minimum without losing any phases.
Here every possible initial L is followed by R, just like phase zero. -/
theorem plateau :
    let c := lineLRLRLRLRRRRRRRRR
    c ∈ comparisons ∧ c.row.period = 3212 ∧ c.row.band.drift = (24,0) ∧
    c.row.minimum = 1 ∧ c.minimum = 2 ∧
    exactOffsets c = [2,4,6] ∧ lineOffsets c = [2,4,6] := by
  refine ⟨?_, ?_⟩
  · change lineLRLRLRLRRRRRRRRR ∈ comparisons
    unfold comparisons
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · decide +kernel

end Example
end AtlasFrontier.Short.Through3884
