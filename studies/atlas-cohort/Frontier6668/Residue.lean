import Frontier3884.Residue
import Frontier6668.Frequency
import Frontier6668.Comparisons
import Frontier6668

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through6668
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets fewer_visits)
open Through876 (Comparison)
open Through1662 (phaseLimit sharp agrees_iff shifts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 7 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 5 ∧
    comparisons.countP (fun c => !c.accepts) = 2 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + Through1296.comparisons.length +
      Through1662.comparisons.length + Through2060.comparisons.length + Through3048.comparisons.length +
      Through3884.comparisons.length + comparisons.length = 318 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1296.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1662.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through2060.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3048.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3884.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 193 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      Through1296.comparisons.countP (fun c => !c.accepts) +
      Through1662.comparisons.countP (fun c => !c.accepts) +
      Through2060.comparisons.countP (fun c => !c.accepts) +
      Through3048.comparisons.countP (fun c => !c.accepts) +
      Through3884.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 57 := by
  obtain ⟨a,b,c⟩ := Through3884.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 62 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 28 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 5 ∧
    comparisons.countP (fun c => (lineOffsets c).isEmpty) = 2 ∧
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
    limits.length = 105 ∧
    (List.range 9).map (fun n => limits.count n) =
      [40,31,11,5,9,2,3,3,1] ∧
    limits.all (fun k => k ≤ 8) = true := by decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LRLLRLLLLLLRLLLL

/-- Ten singletons on y − x = −953. The coarse count misses all alternatives. -/
theorem line_split :
    let c := lineLRLLRLLLLLLRLLLL
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    c ∈ comparisons ∧ c.row.period = 4680 ∧ band.drift = (-20,-20) ∧
    c.row.minimum = 1 ∧ c.minimum = 10 ∧
    (List.range 20).map (fun (i : Nat) => keys.count ((i:Int),(i:Int)-953)) =
      [1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,0,0,0,0,0] ∧
    exactOffsets c = [2,3,5,6,7,8,9,10,12,13,14,15] ∧ lineOffsets c = [] := by
  refine ⟨?_, ?_⟩
  · change lineLRLLRLLLLLLRLLLL ∈ comparisons
    unfold comparisons
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 4 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

end Example

namespace Hidden
open TurmiteLean.Highways.Frontier.LLLLLLLLLRLRRLRR
open Through876 (lineKey lineBlock)

def keys := (departures band period a0).reverse.map (driftKey band.drift)
def rare : List Cell :=
  [(7,167),(6,167),(4,146),(0,161),(2,162),(1,162),(9,170),(9,169)]

theorem minima :
    let c := lineLLLLLLLLLRLRRLRR
    c ∈ comparisons ∧ c.row.period = 5376 ∧ band.drift = (10,10) ∧
    c.row.minimum = 2 ∧ c.minimum = 4 ∧
    exactOffsets c = [1,2,3,4,5,6,7] ∧ lineOffsets c = [1,2,3,4,5] := by
  refine ⟨?_,?_⟩
  · exact List.mem_cons_self
  · decide +kernel

private theorem cover : Frequency.covers keys 3 (fun z => decide (z ∈ rare)) = true :=
  by decide +kernel

private theorem witnesses : rare.all (fun z => keys.count z == 2) = true :=
  by decide +kernel

/-- The complete list of displacement classes attaining the minimum. -/
theorem rare_iff (z : Cell) : keys.count z = 2 ↔ z ∈ rare := by
  constructor
  · intro eq
    exact of_decide_eq_true (Frequency.sound cover (z := z) (by omega) (by omega))
  · intro mem
    simpa using List.all_eq_true.mp witnesses z mem

def lineVisits (z : Cell) :=
  (lineBlock lineLLLLLLLLLRLRRLRR.row).count (lineKey band.drift z)

private theorem totals : rare.all (fun z => decide (61 ≤ lineVisits z)) = true :=
  by decide +kernel

/-- The least-populated lines each have only four visits. Every minimizing
class lies on a line with at least 61 visits, and this bound is attained. -/
theorem hidden :
    (∀ z, keys.count z = 2 → 61 ≤ lineVisits z) ∧
    keys.count (0,161) = 2 ∧ lineVisits (0,161) = 61 := by
  refine ⟨fun z eq => of_decide_eq_true (List.all_eq_true.mp totals z ((rare_iff z).mp eq)),
    (rare_iff _).mpr (by decide),by decide +kernel⟩

end Hidden
end AtlasFrontier.Short.Through6668
