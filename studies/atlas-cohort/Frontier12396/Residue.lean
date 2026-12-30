import Frontier6668.Residue
import Frontier12396.Comparisons
import Frontier12396

/-! A diagnostic counterfactual. Compare the exact grouping with replacing
the drift key by the perpendicular determinant alone. -/
namespace AtlasFrontier.Short.Through12396
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets fewer_visits)
open Through876 (Comparison)
open Through1662 (phaseLimit sharp agrees_iff shifts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_records : comparisons.map Comparison.row = rows := by rfl

theorem line_counts :
    comparisons.length = 6 ∧
    comparisons.all (fun c => c.row.minimum ≤ c.minimum) = true ∧
    comparisons.countP (fun c => c.row.minimum < c.minimum) = 4 ∧
    comparisons.countP (fun c => !c.accepts) = 1 ∧
    comparisons.all (fun c => rotationTest (ant c.row.band) c.row.minimum) = true :=
  by decide +kernel

theorem combined_lines :
    Through576.comparisons.length + Through726.comparisons.length +
      Through876.comparisons.length + Through1124.comparisons.length + Through1296.comparisons.length +
      Through1662.comparisons.length + Through2060.comparisons.length + Through3048.comparisons.length +
      Through3884.comparisons.length + Through6668.comparisons.length + comparisons.length = 324 ∧
    Through576.comparisons.countP (fun c => c.row.minimum < c.minimum) + Through726.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through876.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1124.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1296.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through1662.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through2060.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3048.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through3884.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      Through6668.comparisons.countP (fun c => c.row.minimum < c.minimum) +
      comparisons.countP (fun c => c.row.minimum < c.minimum) = 197 ∧
    Through576.comparisons.countP (fun c => !c.accepts) + Through726.comparisons.countP (fun c => !c.accepts) +
      Through876.comparisons.countP (fun c => !c.accepts) +
      Through1124.comparisons.countP (fun c => !c.accepts) +
      Through1296.comparisons.countP (fun c => !c.accepts) +
      Through1662.comparisons.countP (fun c => !c.accepts) +
      Through2060.comparisons.countP (fun c => !c.accepts) +
      Through3048.comparisons.countP (fun c => !c.accepts) +
      Through3884.comparisons.countP (fun c => !c.accepts) +
      Through6668.comparisons.countP (fun c => !c.accepts) +
      comparisons.countP (fun c => !c.accepts) = 58 := by
  obtain ⟨a,b,c⟩ := Through6668.combined_lines
  obtain ⟨d,_,e,f,_⟩ := line_counts
  exact ⟨by rw [a,d],by rw [b,e],by rw [c,f]⟩

def exactOffsets (c : Comparison) := offsets (ant c.row.band) c.row.minimum
def lineOffsets (c : Comparison) := offsets (ant c.row.band) c.minimum

theorem line_subset (c : Comparison) (mem : c ∈ comparisons) :
    lineOffsets c ⊆ exactOffsets c :=
  fewer_visits (of_decide_eq_true (List.all_eq_true.mp line_counts.2.1 c mem))

/-- Counts are for (spelling, positive phase) pairs, at each rule's minimum. -/
theorem alternatives :
    (comparisons.map (fun c => (exactOffsets c).length)).sum = 53 ∧
    (comparisons.map (fun c => (lineOffsets c).length)).sum = 25 ∧
    comparisons.countP (fun c => exactOffsets c != lineOffsets c) = 4 ∧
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
    limits.length = 90 ∧
    (List.range 13).map (fun n => limits.count n) =
      [37,20,12,5,6,7,2,0,0,0,0,0,1] ∧
    limits.all (fun k => k ≤ 12) = true := by decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LLLLLLLRRRRRRRRR
open Through876 (lineKey lineBlock)

/-- The 24 departures on y − x = 9 represent 24 distinct displacement
classes. Ignoring the residue discards all six alternative phases. -/
theorem line_split :
    let c := lineLLLLLLLRRRRRRRRR
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    c ∈ comparisons ∧ c.row.period = 12396 ∧ band.drift = (24,24) ∧
    c.row.minimum = 1 ∧ c.minimum = 24 ∧
    (lineBlock c.row).count (lineKey band.drift (0,9)) = 24 ∧
    (List.range 24).all (fun i => keys.count ((i:Int),(i:Int)+9) == 1) = true ∧
    exactOffsets c = [1,2,3,4,5,6] ∧ lineOffsets c = [] := by
  refine ⟨?_,?_⟩
  · exact List.mem_cons_self
  · decide +kernel

theorem cutoff (m : Nat) : rotationTest (ant band) m = true ↔ m ≤ 6 :=
  Through1296.rotation_threshold (by decide +kernel) (by decide +kernel) m

end Example

namespace Hidden
open TurmiteLean.Highways.Frontier.LLRLRLLLLRLRRLRR
open Through876 (lineKey lineBlock)

def keys := (departures band period a0).reverse.map (driftKey band.drift)
def rare : List Cell := [(8,-127),(9,-127),(21,-114),(22,-114)]

theorem minima :
    let c := lineLLRLRLLLLRLRRLRR
    c ∈ comparisons ∧ c.row.period = 8148 ∧ band.drift = (-26,-26) ∧
    c.row.minimum = 1 ∧ c.minimum = 4 ∧
    exactOffsets c = [1,3,5,6,7,8,10,13] ∧ lineOffsets c = [7] := by
  refine ⟨?_,?_⟩
  · change lineLLRLRLLLLRLRRLRR ∈ comparisons
    unfold comparisons
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · decide +kernel

private theorem cover : Frequency.covers keys 2 (fun z => decide (z ∈ rare)) = true :=
  by decide +kernel

private theorem witnesses : rare.all (fun z => keys.count z == 1) = true :=
  by decide +kernel

/-- Exactly four displacement classes are visited once. -/
theorem rare_iff (z : Cell) : keys.count z = 1 ↔ z ∈ rare := by
  constructor
  · intro eq
    exact of_decide_eq_true (Frequency.sound cover (z := z) (by omega) (by omega))
  · intro mem
    simpa using List.all_eq_true.mp witnesses z mem

def lineVisits (z : Cell) :=
  (lineBlock lineLLRLRLLLLRLRRLRR.row).count (lineKey band.drift z)

/-- Each singleton lies on one of two densely visited lines. -/
theorem populations :
    rare.map lineVisits = [320,318,320,318] := by decide +kernel

/-- The least-populated line has four visits, yet the least-populated
line containing any singleton has 318 visits. -/
theorem hidden :
    (∀ z, keys.count z = 1 → 318 ≤ lineVisits z) ∧
    keys.count (9,-127) = 1 ∧ lineVisits (9,-127) = 318 := by
  have totals : (rare.map lineVisits).all (fun n => decide (318 ≤ n)) = true := by
    rw [populations]
    decide
  refine ⟨fun z eq => of_decide_eq_true (List.all_eq_true.mp totals _ (List.mem_map_of_mem ((rare_iff z).mp eq))),
    (rare_iff _).mpr (by decide),by decide +kernel⟩

end Hidden
end AtlasFrontier.Short.Through12396
