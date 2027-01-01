import Ten.Changes

/-! Bridge the computational lists to actual unequal comparisons. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR TurmiteInterop.Replay
set_option autoImplicit false
attribute [local irreducible] orbit

def Unequal (i m : Nat) (z : Cell) : Prop :=
  ∃ j l r, Clash band.word (9620165+i) (172*m) (drift m) j z l r

def Common (i : Nat) (z : Cell) : Prop := ∀ m ∈ live i, Unequal i m z

variable (s : axis.Solver band.word 9620165 0 172 marks plan)
         (seg : grid.Segment (ant band) initial at9620165 9620165)
include s seg

theorem unequal_iff {i m : Nat} (pos : 0 < m) (z : Cell) :
    Unequal i m z ↔ z ∈ sites (box i) m := by
  simp only [Unequal,sites,List.mem_map]
  constructor
  · rintro ⟨j,l,r,c⟩
    exact ⟨(j,z),((literal (i:=i) (j:=j) (l:=l) (r:=r) pos s seg z).mp c).1,rfl⟩
  rintro ⟨⟨j,u⟩,h,rfl⟩
  exact ⟨j,ink u,ink (next m u),(literal pos s seg u).mpr ⟨h,rfl,rfl⟩⟩

theorem common_iff {i : Nat} (h : live i ≠ []) (z : Cell) :
    Common i z ↔ z ∈ shared (box i) (live i) := by
  unfold shared
  rw [intersect_iff (by simpa using h)]
  simp only [Common,List.forall_mem_map]
  exact forall_congr' fun m => forall_congr' fun hm =>
    unequal_iff s seg ((listed i m).mp hm).1 z

theorem missing (i : Nat) :
    (2 ≤ (live i).length ∧ ¬ ∃ z, Common i z) ↔ emptyAt i := by
  rw [← no_cell]
  apply and_congr_right
  intro h
  have any : live i ≠ [] := by intro he; simp [he] at h
  simp only [common_iff s seg any,not_exists,List.eq_nil_iff_forall_not_mem]

theorem equal_windows {i : Nat} (z : Cell) :
    (window 1 i → ¬ Common i z) ∧
    (window 2 i → (Common i z ↔ z = (106,-81))) ∧
    (window 3 i → (Common i z ↔ z = (108,-79))) := by
  obtain ⟨a,b,c,_⟩ := shared_windows (i:=i)
  have nonempty {k : Nat} (mem : k ∈ [1,2,3]) (w : window k i) : live i ≠ [] := by
    rw [first_three mem w]; decide
  refine ⟨?_,?_,?_⟩ <;> intro h <;> rw [common_iff s seg (nonempty (by decide) h)]
  · simp [a h]
  · simp [b h]
  · simp [c h]

theorem peak_site {i : Nat} (h : window 15 i) (z : Cell) :
    Common i z ↔ z = (132,-49) := by
  have ne : live i ≠ [] := by rw [(peak_groups h).1];decide
  rw [common_iff s seg ne,(shared_windows (i:=i)).2.2.2.2.2 h,List.mem_singleton]

end AtlasFrontier.Ten
