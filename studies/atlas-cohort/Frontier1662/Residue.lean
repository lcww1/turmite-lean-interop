import Frontier1296.Residue
import Frontier1662.PhaseLimit
import Frontier1662.Comparisons
import Frontier1662

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through1662
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets fewer_visits)
open Through876 (Comparison lineBlock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 24 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 13 ∧
    comparisons.countP (fun c => !c.accepts) = 3 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + Through1296.comparisons.length + comparisons.length = 267 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1296.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 155 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      Through1296.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 44 := by
  obtain ⟨a,b,c⟩ := Through1296.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 178 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 110 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 13 ∧
    comparisons.countP (fun c => (lineOffsets c).isEmpty) = 3 ∧
    comparisons.all (fun c =>
      decide (c.row.minimum < c.minimum) == (exactOffsets c != lineOffsets c)) = true :=
  by decide +kernel

def shifts (w : Word) := (List.range w.turns.length).filter (fun a => 0 < a)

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
    limits.length = 360 ∧
    (List.range 12).map (fun n => limits.count n) =
      [172,86,53,23,16,4,1,3,1,0,0,1] ∧
    limits.all (fun k => k ≤ 11) = true := by decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LLLRLLRLLLLLLRRR

/-- The exact minimum is two on y-x = −903. The smallest whole-line
total is nine on y-x = −883, where three classes contribute three each. -/
theorem line_split :
    let c := lineLLLRLLRLLLLLLRRR
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    c ∈ comparisons ∧ c.row.period = 1500 ∧ band.drift = (6,6) ∧
    c.row.minimum = 2 ∧ c.minimum = 9 ∧
    (List.range 6).map (fun (i : Nat) => keys.count ((i : Int), (i : Int)-903)) = [3,0,2,3,0,2] ∧
    (List.range 6).map (fun (i : Nat) => keys.count ((i : Int), (i : Int)-883)) = [0,3,0,3,0,3] ∧
    exactOffsets c = [1,4,7,8,9,10,11] ∧ lineOffsets c = [] := by
  refine ⟨?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 4 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

theorem longest :
    let c := lineLRLRRLRLRLRRLRLR
    c.row.period = 1384 ∧ phaseLimit (ant c.row.band) 7 = 11 ∧
    offsets (ant c.row.band) 11 = [7] ∧ offsets (ant c.row.band) 12 = [] :=
  by decide +kernel

end Example
end AtlasFrontier.Short.Through1662
