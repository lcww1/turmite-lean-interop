import Cohort.Semantics

/-! Trace keys referenced by rows satisfying a given condition. A key is
a source spelling and need not identify a distinct geometric path. -/
namespace AtlasCohort
set_option autoImplicit false

def traceKeys (keep : Row → Bool) : List (List TurmiteLean.Rotor) :=
  ((families.filter fun f => f.rows.any keep).map fun f => f.entry.opening.turns) ++
  ((shorter.filter keep).map fun r => r.trace.turns)

theorem traceKeys_spec (keep : Row → Bool) (w : List TurmiteLean.Rotor) :
    w ∈ traceKeys keep ↔ ∃ r ∈ cohort, keep r = true ∧ r.trace.turns = w := by
  simp only [traceKeys,List.mem_append,List.mem_map,List.mem_filter,List.any_eq_true]
  constructor
  · rintro (⟨f,⟨mf,r,mr,k⟩,rfl⟩ | ⟨r,⟨mr,k⟩,rfl⟩)
    · refine ⟨r,List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨f,mf,mr⟩)),k,?_⟩
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mr
      rfl
    · exact ⟨r,List.mem_append.mpr (.inr mr),k,rfl⟩
  · rintro ⟨r,m,k,rfl⟩
    rcases List.mem_append.mp m with h | h
    · obtain ⟨f,mf,mr⟩ := List.mem_flatMap.mp h
      left
      refine ⟨f,⟨mf,r,mr,k⟩,?_⟩
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mr
      rfl
    · exact Or.inr ⟨r,⟨h,k⟩,rfl⟩

set_option maxRecDepth 65536
theorem trace_totals :
    (traceKeys (fun _ => true)).Nodup ∧ (traceKeys (fun _ => true)).length = 99 ∧
    (traceKeys Row.primitive).Nodup ∧ (traceKeys Row.primitive).length = 98 := by
  refine ⟨distinct_of_codes ?_,?_,distinct_of_codes ?_,?_⟩ <;> decide +kernel
end AtlasCohort
