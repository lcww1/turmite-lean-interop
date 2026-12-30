import Frontier24504.Residue
import Frontier35252.Patterns
import Frontier35252.Comparisons
import Frontier35252

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through35252
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets fewer_visits)
open Through876 (Comparison)
open Through1662 (phaseLimit sharp agrees_iff shifts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 2 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 1 ∧
    comparisons.countP (fun c => !c.accepts) = 1 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + Through1296.comparisons.length +
      Through1662.comparisons.length + Through2060.comparisons.length + Through3048.comparisons.length +
      Through3884.comparisons.length + Through6668.comparisons.length + Through12396.comparisons.length + Through24504.comparisons.length + comparisons.length = 328 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1296.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1662.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through2060.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3048.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3884.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through6668.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through12396.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through24504.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 199 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      Through1296.comparisons.countP (fun c => !c.accepts) +
      Through1662.comparisons.countP (fun c => !c.accepts) +
      Through2060.comparisons.countP (fun c => !c.accepts) +
      Through3048.comparisons.countP (fun c => !c.accepts) +
      Through3884.comparisons.countP (fun c => !c.accepts) +
      Through6668.comparisons.countP (fun c => !c.accepts) +
      Through12396.comparisons.countP (fun c => !c.accepts) +
      Through24504.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 60 := by
  obtain ⟨a,b,c⟩ := Through24504.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 21 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 11 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 1 ∧
    comparisons.countP (fun c => (lineOffsets c).isEmpty) = 1 ∧
    comparisons.countP (fun c => decide (c.row.minimum < c.minimum) &&
      (exactOffsets c == lineOffsets c)) = 0 :=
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
    limits.length = 30 ∧
    (List.range 5).map (fun n => limits.count n) =
      [9,11,6,1,3] ∧
    limits.all (fun k => k ≤ 4) = true := by decide +kernel

namespace Split
open TurmiteLean.Highways.Frontier.LRLLRLRRLLLLLRLL

/-- The line test erases all ten positive alternatives. -/
theorem minima :
    let c := lineLRLLRLRRLLLLLRLL
    c ∈ comparisons ∧ c.row.period = 33136 ∧ band.drift = (66,-66) ∧
    c.row.minimum = 1 ∧ c.minimum = 18 ∧
    exactOffsets c = [2,3,5,8,9,10,11,12,14,15] ∧ lineOffsets c = [] := by
  refine ⟨List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 4 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

end Split

namespace Preserved
open TurmiteLean.Highways.Frontier.LLRLRLLRLLRLLLLL

theorem minima :
    let c := lineLLRLRLLRLLRLLLLL
    c ∈ comparisons ∧ c.row.period = 35252 ∧ band.drift = (26,-78) ∧
    c.row.minimum = 1 ∧ c.minimum = 1 ∧
    exactOffsets c = [1,3,5,6,8,9,11,12,13,14,15] ∧ lineOffsets c = exactOffsets c := by
  refine ⟨List.mem_cons_self,?_⟩
  decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 4 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

end Preserved

/-- Final census on the 886 supplied records. Each record contributes once,
even when several positive offsets work for that word. -/
def group (flex : Bool) := combined.filter fun r => r.flex == flex

def visitCounts (flex : Bool) :=
  let visits := (group flex).map Record.minimum
  (List.range 8).map fun i => visits.count (i+1)

theorem visit_census :
    ((group true).map Record.period).sum = 668168 ∧
    ((group false).map Record.period).sum = 5244 ∧
    combined.all (fun r => 1 ≤ r.minimum ∧ r.minimum ≤ 8) = true ∧
    visitCounts true = [618,186,49,10,2,1,0,1] ∧
    visitCounts false = [0,8,8,3,0,0,0,0] := by decide +kernel

/-- One count per word, using all positive offsets at the exact visit minimum.
Membership and uniqueness follow from Through1296.offsets_iff and unique_offsets. -/
def sizes := combined.map fun r => (offsets (ant r.band) r.minimum).length

theorem offset_census :
    sizes.sum = 5596 ∧ sizes.all (fun n => n ≤ 13) = true ∧
    (List.range 14).map (fun n => sizes.count n) =
      [19,28,45,53,77,74,117,155,129,104,62,12,9,2] := by decide +kernel

end AtlasFrontier.Short.Through35252
