import Gap726.Solver

/-! Three interruptions clear at the same residue, one cycle apart. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

def waitFor (m : Nat) := if m = 1 then 27 else if m = 2 then 751 else if m = 3 then 1479 else 2165

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (101300+i) ↔ waitFor m ≤ i ∧
      (m = 1 → i < 201 ∨ 713 ≤ i) ∧ (m = 2 → i < 1045 ∨ 1439 ≤ i) ∧
      (m = 3 → i < 1709 ∨ 2165 ≤ i) := by
  rw [multiples _ _ hm]
  simp only [Diagonal.accepts,bands,some_cons,Diagonal.Band.Includes,
    Diagonal.Band.Free,List.forall_mem_cons]
  simp
  unfold waitFor
  repeat' first | split | omega

theorem exact_schedule (m S : Nat) (hm : 0 < m) :
    Pass m S ↔ 101300 + waitFor m ≤ S ∧
      (m = 1 → S < 101501 ∨ 102013 ≤ S) ∧ (m = 2 → S < 102345 ∨ 102739 ≤ S) ∧
      (m = 3 → S < 103009 ∨ 103465 ≤ S) := by
  by_cases lo : 101300 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ hm]
    omega
  constructor
  · intro yes
    exact (lo ((all _ _ _).mp yes).1).elim
  · intro early
    omega

theorem first (m : Nat) (hm : 0 < m) : Pass m (101300 + waitFor m) := by
  rw [schedule _ _ hm]
  unfold waitFor
  repeat' first | split | omega

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 101300 S ↔ (m = 1 ∧ S = 101501) ∨ (m = 2 ∧ S = 102345) ∨
      (m = 3 ∧ S = 103009) := by
  constructor
  · rintro ⟨⟨i,rfl,h⟩,no,_⟩
    rw [exact_schedule _ _ hm] at no h
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · refine ⟨⟨200,rfl,?_⟩,?_,102013,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]
  · refine ⟨⟨1044,rfl,?_⟩,?_,102739,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]
  · refine ⟨⟨1708,rfl,?_⟩,?_,103465,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 103465 ≤ S := by
  constructor
  · intro h
    have := ((exact_schedule 4 S (by decide)).mp (h 4 (by decide))).1
    exact this
  intro late m hm
  rw [exact_schedule _ _ hm]
  unfold waitFor
  repeat' first | split | omega

theorem stabilizes (n : Nat) :
    (∀ m, 0 < m → n ≤ m → ∀ S, Pass m S ↔ 103465 ≤ S) ↔ 4 ≤ n := by
  constructor
  · intro h
    by_cases small : n ≤ 3
    · have := (h 3 (by decide) small 102779).mp (first 3 (by decide))
      omega
    omega
  intro h m hm lo S
  rw [exact_schedule m S hm]
  unfold waitFor
  repeat' first | split | omega

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
