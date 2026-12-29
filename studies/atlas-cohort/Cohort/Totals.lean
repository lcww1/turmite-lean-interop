import Cohort.Semantics

/-! The finite census. These reductions run in the kernel. No CSV reader,
generated proof oracle or external axiom participates in the statements. -/
namespace AtlasCohort
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem sizes : direct.length = 3158 ∧ shorter.length = 13 ∧ cohort.length = 3171 :=
  by decide +kernel

theorem unique_words : (cohort.map Row.turns).Nodup := by
  apply distinct_of_codes
  decide +kernel

theorem tests : cohort.all Row.flex = true := by decide +kernel

theorem primitive_total : cohort.countP Row.primitive = 3148 := by decide +kernel

theorem shorter_primitive : shorter.countP Row.primitive = 13 := by decide +kernel

theorem direct_primitive : direct.countP Row.primitive = 3135 := by
  have n := primitive_total
  rw [cohort,List.countP_append,shorter_primitive] at n
  exact Nat.add_right_cancel (show direct.countP Row.primitive + 13 = 3135 + 13 from n)

/-- Every distinct literal member has the asserted least positional lag and
drift, exact minimum on cleared blocks and the full flexible alternative. -/
theorem classified (r : Row) (mem : r ∈ cohort) :
    r.Geometry ∧ r.Flexible ∧
    (∃ a, r.first = some a ∧ 0 < a ∧ a < r.ant.turns.length ∧
      TurmiteInterop.Itinerary.Agrees r.ant r.m a ∧
      ∀ b, 0 < b → b < a → ¬ TurmiteInterop.Itinerary.Agrees r.ant r.m b) := by
  have ok := List.all_eq_true.mp tests r mem
  have geo := geometry r mem
  exact ⟨geo,(r.flex_iff geo).mp ok,r.first_spec ok⟩

theorem flex_count (l : List Row) (sub : ∀ r ∈ l, r ∈ cohort) :
    l.countP Row.flex = l.length ∧ l.countP (fun r => !r.flex) = 0 := by
  have yes : ∀ r ∈ l, r.flex = true :=
    fun r m => List.all_eq_true.mp tests r (sub r m)
  exact ⟨List.countP_eq_length.mpr yes,
    List.countP_eq_zero.mpr (fun r m => by simp [yes r m])⟩

private theorem split_length (p : Row → Bool) (l : List Row) :
    (l.filter p).length + (l.filter (fun r => !p r)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x <;> simp [h] <;> omega

/-- Counts by literal spelling, with the two primitive subgroups distinguished. -/
theorem census :
    cohort.length = 3171 ∧ cohort.countP Row.flex = 3171 ∧
    cohort.countP (fun r => !r.flex) = 0 ∧
    (cohort.filter Row.primitive).length = 3148 ∧
    (cohort.filter Row.primitive).countP Row.flex = 3148 ∧
    (cohort.filter Row.primitive).countP (fun r => !r.flex) = 0 ∧
    (cohort.filter (fun r => !r.primitive)).length = 23 ∧
    (cohort.filter (fun r => !r.primitive)).countP Row.flex = 23 ∧
    direct.countP Row.primitive = 3135 ∧ shorter.countP Row.primitive = 13 := by
  have all := flex_count cohort (fun _ m => m)
  have roots := flex_count (cohort.filter Row.primitive) (fun _ m => (List.mem_filter.mp m).1)
  have powers := flex_count (cohort.filter (fun r => !r.primitive)) (fun _ m => (List.mem_filter.mp m).1)
  have nr := primitive_total
  rw [List.countP_eq_length_filter] at nr
  have np : (cohort.filter (fun r => !r.primitive)).length = 23 := by
    have split := split_length Row.primitive cohort
    rw [nr,sizes.2.2] at split
    exact Nat.add_left_cancel (show 3148 + _ = 3148 + 23 from split)
  exact ⟨sizes.2.2,all.1.trans sizes.2.2,all.2,nr,roots.1.trans nr,roots.2,
    np,powers.1.trans np,direct_primitive,shorter_primitive⟩

end AtlasCohort
