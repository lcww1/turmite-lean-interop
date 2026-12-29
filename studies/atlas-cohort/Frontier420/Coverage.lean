import Frontier420.Schedule

/-! The first 20 records and the prefix schedule partition the proved
roster by literal spelling. External catalogue completeness is checked
separately against the pinned data. -/
namespace AtlasFrontier.Short.Through420
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem partition : combined = cases ++ schedule.map Prefix.row := by
  rw [exact_schedule]
  simp only [combined,Through320.combined,Through256.combined,Short.combined,List.append_assoc]

theorem disjoint :
    ∀ r ∈ cases, ∀ p ∈ schedule, r.spelling ≠ p.row.spelling := by
  have h := distinct
  rw [partition, List.map_append, List.nodup_append] at h
  intro r hr p hp
  exact h.2.2 _ (List.mem_map_of_mem hr) _ (List.mem_map_of_mem (List.mem_map_of_mem hp))

theorem unscheduled (r : Record) (mem : r ∈ combined) :
    r ∈ cases ↔ ∀ p ∈ schedule, r.spelling ≠ p.row.spelling := by
  refine ⟨disjoint r,fun absent => ?_⟩
  rw [partition, List.mem_append] at mem
  rcases mem with earlier|later
  · exact earlier
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp later
    exact (absent p hp rfl).elim

theorem split_counts :
    cases.length = 20 ∧ cases.countP Record.flex = 1 ∧
    (schedule.map Prefix.row).all Record.flex = true ∧
    combined.countP (fun r => 320 < r.period ∧ r.period ≤ 420) = 111 ∧
    (cases.filter (fun r => 320 < r.period)).all (fun r => !r.flex) = true ∧
    cases.countP (fun r => r.period == 368) = 1 ∧
    cases.countP (fun r => r.period == 400) = 4 ∧
    combined.countP (fun r => 320 < r.period ∧ !r.flex) = 5 := by decide +kernel

end AtlasFrontier.Short.Through420
