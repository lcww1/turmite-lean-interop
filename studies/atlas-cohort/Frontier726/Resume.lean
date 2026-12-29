import Frontier726.Seeds
import Frontier726.Windows

namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem exact_rows : seeds.map Opening.row = rows := by rfl

theorem fits : reports.all (fun x => decide (coversFrame x.2 grid ∧ 256 ≤ x.1.clock)) = true :=
  by decide +kernel

/-- Every selected row has a checked full-state prefix of 256 moves. -/
theorem prefixes (r : Record) (mem : r ∈ rows) :
    ∃ x ∈ seeds, x.row = r ∧ grid.Segment (ant r.band) initial x.last 256 := by
  rw [← exact_rows] at mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨x,h,rfl,x.proof⟩

/-- The 256 verified moves may be removed from the next proof obligation.
The conclusion still classifies the entire blank path. -/
theorem resume (x : Opening) (mem : x ∈ seeds) {w : Window}
    (pair : (x.row,w) ∈ reports)
    (rest : Remaining x.row w (grid.decode x.last) (x.row.clock-256)) :
    Classified x.row.band blank x.row.clock x.row.period x.row.minimum true := by
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp fits _ pair)
  have entry := resume_entry x.proof sub le (List.all_eq_true.mp cutoffs.2 _ pair) rest
  have row : x.row ∈ rows := exact_rows ▸ List.mem_map_of_mem mem
  exact (classified x.row row).2 entry

end AtlasFrontier.Short.Through726
