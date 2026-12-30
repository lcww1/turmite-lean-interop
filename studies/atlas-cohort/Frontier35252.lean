import Frontier35252.Roster
import Frontier24504
import Cohort.Distinct

/-! The next 2 conditional records, disjoint from the earlier 884.
The interval is open at 24504 and closed at 35252. The comparison with
the original catalogue lives in verify_35252.py. -/
namespace AtlasFrontier.Short.Through35252
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def combined := Through24504.combined ++ rows

theorem census :
    rows.length = 2 ∧ rows.all Record.flex = true ∧
    rows.all Record.primitive = true ∧ (rows.all fun r => 24504 < r.period ∧ r.period ≤ 35252) = true ∧
    (rows.map Record.period).sum = 68388 := by decide +kernel

theorem minima : rows.countP (fun r => r.minimum == 1) = 2 ∧
    rows.countP (fun r => r.minimum == 2) = 0 := by decide +kernel

theorem distinct : (combined.map Record.spelling).Nodup := by
  apply AtlasCohort.distinct_of_codes
  decide +kernel

theorem totals : combined.length = 886 ∧ combined.countP Record.flex = 867 ∧
    combined.countP (fun r => !r.flex) = 19 ∧ combined.all Record.primitive = true :=
  by decide +kernel

theorem periods :
    combined.countP (fun r => r.period ≤ 35252) = 886 ∧
    (combined.map Record.period).sum = 673412 := by decide +kernel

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

end AtlasFrontier.Short.Through35252
