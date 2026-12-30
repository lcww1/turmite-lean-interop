import Marked196.Solver

/-! The two interrupted schedules have the same recovery time. -/
namespace AtlasFrontier.Short30.LLLLLRLLLRLRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

def waitFor (m : Nat) := if m ≤ 4 then 33 else if m ≤ 6 then 423 else 425

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (86451+i) ↔ waitFor m ≤ i ∧
      (m = 3 → i < 411 ∨ 423 ≤ i) ∧ (m = 4 → i < 89 ∨ 423 ≤ i) := by
  rw [multiples _ _ hm]
  simp only [Diagonal.accepts,bands,some_cons,Diagonal.Band.Includes,
    Diagonal.Band.Free,List.forall_mem_cons]
  simp
  unfold waitFor
  repeat' first | split | omega

theorem exact_schedule (m S : Nat) (hm : 0 < m) :
    Pass m S ↔ 86451 + waitFor m ≤ S ∧
      (m = 3 → S < 86862 ∨ 86874 ≤ S) ∧ (m = 4 → S < 86540 ∨ 86874 ≤ S) := by
  by_cases lo : 86451 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ hm]
    omega
  constructor
  · intro yes
    exact (lo ((all _ _ _).mp yes).1).elim
  · intro early
    omega

theorem first (m : Nat) (hm : 0 < m) : Pass m (86451 + waitFor m) := by
  rw [schedule _ _ hm]
  unfold waitFor
  repeat' first | split | omega

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 86451 S ↔ (m = 3 ∧ S = 86862) ∨ (m = 4 ∧ S = 86540) := by
  constructor
  · rintro ⟨⟨i,rfl,h⟩,no,_⟩
    rw [exact_schedule _ _ hm] at no h
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · refine ⟨⟨410,rfl,?_⟩,?_,86874,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]
  · refine ⟨⟨88,rfl,?_⟩,?_,86874,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 86876 ≤ S := by
  constructor
  · intro h
    have := ((exact_schedule 7 S (by decide)).mp (h 7 (by decide))).1
    exact this
  intro late m hm
  rw [exact_schedule _ _ hm]
  unfold waitFor
  repeat' first | split | omega

theorem stabilizes (n : Nat) :
    (∀ m, 0 < m → n ≤ m → ∀ S, Pass m S ↔ 86876 ≤ S) ↔ 7 ≤ n := by
  constructor
  · intro h
    by_cases small : n ≤ 6
    · have := (h 6 (by decide) small 86874).mp (first 6 (by decide))
      omega
    omega
  intro h m hm lo S
  rw [exact_schedule m S hm]
  unfold waitFor
  repeat' first | split | omega

end AtlasFrontier.Short30.LLLLLRLLLRLRLLR
