import Peak25.Reduction
import GapBlank.First

/-! Waiting tests preserve the common intersection at every interruption
of this example, including starts below its maximum. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] orbit

variable {T i m : Nat} (c : ArrivalWithMarks T)

theorem ordered_waits {a b : Nat} (le : a ≤ b) : initialWait a ≤ initialWait b := by
  unfold initialWait firstPass key
  repeat first | omega | split

include c

theorem start_bound (pos : 0 < m) (fails : ¬ Test T i m) : 42 ≤ m := by
  apply Classical.byContradiction
  intro h
  have low : initialWait m = 0 := by unfold initialWait firstPass key;repeat first | omega | split
  have no : contains (pauses m) i = false := by
    have check : ((List.range 42).all fun k => (pauses k).isEmpty) = true := by decide
    have e := List.all_eq_true.mp check _ (List.mem_range.mpr (Nat.lt_of_not_ge h))
    rw [List.isEmpty_iff.mp e]
    rfl
  exact fails ((multiples c i m pos).mpr ⟨by omega,no⟩)

theorem first_fails (hi : i < 7544) :
    ∃ m, GapBlank.First band.word (T+i) 184 axis.d m ∧
      ∀ n, m ≤ n → Test T (i+184*n) n := by
  have one : 0 < 87 ∧ ¬ Test T i 87 := by
    refine ⟨by decide,fun hit => ?_⟩
    have := ((multiples c i 87 (by decide)).mp hit).1
    change 7544 ≤ i at this
    omega
  suffices haveFirst : ∀ k, 0 < k ∧ ¬ Test T i k → ∃ m,
      GapBlank.First band.word (T+i) 184 axis.d m by
    obtain ⟨m,h⟩ := haveFirst _ one
    have lo := start_bound c (i:=i) h.1 h.2.1
    exact ⟨m,h,fun n ge => (multiples c _ n (by omega)).mpr (upper (by omega) (by omega))⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hit
    by_cases earlier : ∃ j, j < k ∧ 0 < j ∧ ¬ Test T i j
    · obtain ⟨j,l,prev⟩ := earlier
      exact ih j l prev
    exact ⟨k,hit.1,hit.2,fun n pos bad =>
      Nat.le_of_not_lt (fun lt => earlier ⟨n,lt,pos,bad⟩)⟩

theorem each_offset (hi : i < 7544) : ∃ z, AllFailed T i z := by
  obtain ⟨m,h,later⟩ := first_fails c hi
  apply GapBlank.first_exists (m:=m) (fun t ht => (solver c).tail.tr t (by omega))
    (by decide) (by decide) h
  intro n le
  rw [Nat.add_assoc]
  exact later _ le

theorem every_overlap (active : live i ≠ []) (z : Cell) :
    Shared T i z ↔ AllFailed T i z := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ active
  have ⟨pos,hit⟩ := (listed i k).mp hk
  have hi := bounds (interval_bounds pos) hit
  obtain ⟨m,h,later⟩ := first_fails c (by omega : i < 7544)
  have bad : ¬ Test T i k := fun good =>
    Bool.noConfusion (hit.symm.trans ((multiples c i k pos).mp good).2)
  have le := h.2.2 k pos bad
  have passed : initialWait m ≤ i := Nat.le_trans (ordered_waits le) (by omega)
  have mem : m ∈ live i := by
    apply (listed i m).mpr
    refine ⟨h.1,?_⟩
    cases e : contains (pauses m) i with
    | true => rfl
    | false => exact (h.2.1 ((multiples c i m h.1).mpr ⟨passed,e⟩)).elim
  constructor
  · intro shared
    refine (GapBlank.first_iff (fun t ht => (solver c).tail.tr t (by omega))
      (by decide) (by decide) h ?_).mpr (shared m mem)
    intro n ge
    rw [Nat.add_assoc]
    exact later _ ge
  intro all n entry
  have both := (listed _ _).mp entry
  exact all n both.1 (fun yes =>
    Bool.noConfusion (both.2.symm.trans ((multiples c i n both.1).mp yes).2))

end AtlasFrontier.LastFailure.Peak25
