import Short350.Intervals

/-! Reduce the coverage and run-count checks for long periods to the
certified chain of half-open intervals. -/
namespace AtlasFrontier.Short700.Runs
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure Short62 Short350.Intervals
set_option autoImplicit false
variable {p : Nat} {rows : List Profile}

theorem covered (d : Cell) (sites : List Cell) (h : chain p 0 rows = true) :
    covers p (compile d sites rows) = true := by
  simp only [covers,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq]
  intro i hi
  obtain ⟨r,m,hz⟩ := at_index h (Nat.zero_le i) hi
  exact ⟨_,List.mem_map_of_mem m,hz⟩

theorem found (h : chain p 0 rows = true) :
    ((List.range p).all fun i =>
      (rows.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true := by
  simp only [List.all_eq_true,List.mem_range,List.find?_isSome,decide_eq_true_eq]
  exact fun i hi => at_index h (Nat.zero_le i) hi

theorem counted (B : Panel) (h : chain p 0 rows = true) {n : Nat}
    (val : 1 + (rows.map (charge (panelAt B rows))).sum = n) :
    1 + changes (panelAt B rows) (p-1) = n := by
  rw [tally h (fun _ m _ z => panel h m z)]
  simpa [changes] using val

end AtlasFrontier.Short700.Runs
