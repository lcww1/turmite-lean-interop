import Frontier.Roster

/-! One flexible control and the complete rigid subgroup selected by the
pinned survey. The correspondence to external file bytes is checked separately. -/
namespace AtlasFrontier
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def rigidRows := cases.filter fun r => !r.flex
def flexibleRows := cases.filter Record.flex

theorem census :
    cases.length = 20 ∧ (cases.map Record.spelling).Nodup ∧
    cases.all Record.primitive = true ∧
    rigidRows.length = 19 ∧ flexibleRows.length = 1 := by
  decide +kernel

theorem primitive (r : Record) (mem : r ∈ cases) :
    ¬ ∃ b : TurmiteLean.Highways.Word, ∃ k, 2 ≤ k ∧
      TurmiteLean.Highways.Short.blocks b k = r.spelling :=
  (AtlasCohort.primitive_iff r.band.word).mp (List.all_eq_true.mp census.2.2.1 r mem)

/-- One entrance premise per rule. No other row's entrance is needed. -/
theorem rigid (r : Record) (mem : r ∈ rigidRows) :
    Rigid r.band (PowerTransfer.state (r.band.expand r.start)) r.period ∧
    (r.Hit → Rigid r.band blank r.period) := by
  have flag : r.flex = false := by simpa using (List.mem_filter.mp mem).2
  exact ⟨by simpa [flag] using r.panel.outcome,
    fun hit => by simpa [flag] using (r.from_blank hit).outcome⟩

theorem flexible (r : Record) (mem : r ∈ flexibleRows) :
    Flexible r.band (PowerTransfer.state (r.band.expand r.start)) r.period ∧
    (r.Hit → Flexible r.band blank r.period) := by
  have flag := (List.mem_filter.mp mem).2
  exact ⟨by simpa [flag] using r.panel.outcome,
    fun hit => by simpa [flag] using (r.from_blank hit).outcome⟩

end AtlasFrontier
