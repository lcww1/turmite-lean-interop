import Frontier576.Roster
import Frontier420
import Cohort.Distinct

/-! The next 77 conditional records, disjoint from the earlier 558.
The interval is open at 420 and closed at 576. The comparison with
the original catalogue lives in verify_576.py. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def combined := Through420.combined ++ rows

theorem census :
    rows.length = 77 ∧ rows.all Record.flex = true ∧
    rows.all Record.primitive = true ∧ (rows.all fun r => 420 < r.period ∧ r.period ≤ 576) = true ∧
    (rows.map Record.period).sum = 38666 := by decide +kernel

theorem minima :
    rows.countP (fun r => r.minimum == 1) = 52 ∧
    rows.countP (fun r => r.minimum == 2) = 15 ∧
    rows.countP (fun r => r.minimum == 3) = 8 ∧
    rows.countP (fun r => r.minimum == 4) = 2 := by decide +kernel

theorem distinct : (combined.map Record.spelling).Nodup := by
  apply AtlasCohort.distinct_of_codes
  decide +kernel

theorem totals : combined.length = 635 ∧ combined.countP Record.flex = 616 ∧
    combined.countP (fun r => !r.flex) = 19 ∧ combined.all Record.primitive = true :=
  by decide +kernel

theorem periods :
    combined.countP (fun r => r.period ≤ 576) = 635 ∧
    (combined.map Record.period).sum = 178828 := by decide +kernel

theorem primitive (r : Record) (mem : r ∈ rows) :
    ¬ ∃ b : TurmiteLean.Highways.Word, ∃ k, 2 ≤ k ∧
      TurmiteLean.Highways.Short.blocks b k = r.spelling :=
  (AtlasCohort.primitive_iff r.band.word).mp (List.all_eq_true.mp census.2.2.1 r mem)

/-- Least lag, displacement, visit count and the full flexible alternative.
Only the blank path requires the entry premise for this record. -/
theorem classified (r : Record) (mem : r ∈ rows) :
    Classified r.band (PowerTransfer.state (r.band.expand r.start))
        0 r.period r.minimum true ∧
    (r.Hit → Classified r.band blank r.clock r.period r.minimum true) := by
  rw [← List.all_eq_true.mp census.2.1 r mem]
  exact ⟨r.panel, r.from_blank⟩

theorem flexible (r : Record) (mem : r ∈ rows) :
    Flexible r.band (PowerTransfer.state (r.band.expand r.start)) r.period ∧
    (r.Hit → Flexible r.band blank r.period) :=
  ⟨(classified r mem).1.outcome,fun h => ((classified r mem).2 h).outcome⟩

end AtlasFrontier.Short.Through576
