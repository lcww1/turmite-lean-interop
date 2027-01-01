import Peak25.Schedule

/-! The two smaller multipliers finish before the other 25 begin.
Among the latter, every interruption of multiplier 62 is covered by all
the others. Thus only its four intervals can give the maximum. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536

def rest := List.range' 63 24
def group := 62 :: rest

def Peak (i : Nat) :=
  (5402 ≤ i ∧ i < 5520) ∨ (5536 ≤ i ∧ i < 5704) ∨
  (5770 ≤ i ∧ i < 5888) ∨ (5904 ≤ i ∧ i < 6022)

theorem first_peak (i : Nat) : contains (pauses 62) i = true ↔ Peak i := by
  change contains [(5402,5520),(5536,5704),(5770,5888),(5904,6022)] i = true ↔ _
  simp [contains,Peak]

theorem covered {i : Nat} (h : Peak i) {m : Nat} (mem : m ∈ rest) :
    contains (pauses m) i = true := by
  have check : (rest.all fun n => (pauses n).any fun e =>
    decide (e.1 ≤ 5402 ∧ 6022 ≤ e.2)) = true := by decide
  obtain ⟨e,p,k⟩ := List.any_eq_true.mp (List.all_eq_true.mp check m mem)
  have := of_decide_eq_true k
  unfold Peak at h
  exact contains_iff.mpr ⟨e,p,by omega,by omega⟩

theorem late {i : Nat} (h : 368 ≤ i) :
    live i = active pauses group i := by
  have eq : candidates = 42::51::group := by decide
  have x : contains (pauses 42) i = false := by
    change contains [(16,134)] i = false
    simp [contains];omega
  have y : contains (pauses 51) i = false := by
    change contains [(200,368)] i = false
    simp [contains];omega
  simp [live,active,eq,x,y]

theorem full {i : Nat} (h : Peak i) : live i = group := by
  have lo : 368 ≤ i := by unfold Peak at h;omega
  rw [late lo,active]
  exact List.filter_eq_self.mpr (by
    intro m hm
    rcases List.mem_cons.mp hm with rfl|mem
    · exact (first_peak i).mpr h
    · exact covered h mem)

theorem maximum (i : Nat) : (live i).length ≤ 25 ∧ ((live i).length = 25 ↔ Peak i) := by
  by_cases h : Peak i
  · rw [full h]
    exact ⟨by decide,iff_of_true (by decide) h⟩
  suffices small : (live i).length < 25 from ⟨by omega,iff_of_false (by omega) h⟩
  by_cases hi : 368 ≤ i
  · have no : contains (pauses 62) i = false := by
      cases e : contains (pauses 62) i with
      | true => exact (h ((first_peak i).mp e)).elim
      | false => rfl
    rw [late hi,active,group,List.filter_cons]
    simp only [no,Bool.false_eq_true,ite_false]
    exact Nat.lt_succ_of_le ((at_most (rows:=pauses) (candidates:=rest) (by decide) i).2)
  have check : ((List.range 368).all fun j => decide ((live j).length < 25)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr (by omega)))

theorem peak_size :
    ((List.range 7544).filter fun i => contains (pauses 62) i).length = 522 ∧
    522 * group.length = 13050 := by decide +kernel

end AtlasFrontier.LastFailure.Peak25
