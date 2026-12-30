import GapReturn60.Return

/-! Gaps on the actual blank path last exactly 42 starts. The final two
are separated by 56 successes. Large multipliers share a sharp onset. -/
namespace AtlasFrontier.GapReturn60.LLLLLLRRLRRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

/-- Each interruption consists of precisely 42 successive failures. -/
theorem width {m S : Nat} (hm : 0 < m) (h : Gap (Pass m) 560150 S) :
    (∀ j, j < 42 → ¬ Pass m (S+j)) ∧ Pass m (S+42) := by
  obtain ⟨k,mem,rfl⟩ := (gaps _ _ hm).mp h
  obtain ⟨i,eq,yes⟩ := h.1
  have early := start m hm _ yes
  constructor
  · intro j hj
    rw [Nat.add_assoc 560150, Nat.add_assoc 560150,schedule _ _ hm]
    rw [show (98*k+31+j)/98 = k by omega]
    exact fun yes => yes.2 ⟨mem,by omega,by omega⟩
  rw [Nat.add_assoc 560150,Nat.add_assoc 560150,schedule _ _ hm]
  omega

/-- The 27 consecutive clear multipliers and the returning pair of gaps. -/
theorem last_return (S : Nat) :
    (∀ m, 33 ≤ m → m ≤ 59 → (Pass m S ↔ 560909 ≤ S)) ∧
    (Pass 60 S ↔ 560909 ≤ S ∧ (S < 560965 ∨ 561007 ≤ S) ∧
        (S < 561063 ∨ 561105 ≤ S)) := by
  by_cases lo : 560150 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    constructor
    · intro m l u
      rw [schedule _ _ (by omega),corner_iff]
      unfold firstPass
      repeat' first | split | omega
    · rw [schedule _ _ (by decide),corner_iff,show firstPass 60 = 759 by decide]
      omega
  constructor
  · intro m l u
    constructor
    · intro yes
      have := start m (by omega) S yes
      omega
    · intro h'
      omega
  constructor
  · intro yes
    have := start 60 (by decide) S yes
    omega
  · intro h'
    omega

private theorem large (m S : Nat) (h : 61 ≤ m) : Pass m S ↔ 561105 ≤ S := by
  by_cases lo : 560150 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ (by omega),corner_iff]
    unfold firstPass
    repeat' first | split | omega
  constructor
  · intro yes
    have := start m (by omega) S yes
    omega
  · intro h'
    omega

/-- All positive multipliers work simultaneously exactly from this move. -/
theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 561105 ≤ S := by
  constructor
  · exact fun h => (large 61 S (by decide)).mp (h 61 (by decide))
  intro le m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 560150 ≤ S by omega)
  rw [schedule _ _ hm,corner_iff]
  unfold firstPass
  repeat' first | split | omega

/-- 61 is the least multiplier threshold giving the common schedule. -/
theorem stabilizes (n : Nat) :
    (∀ m, 0 < m → n ≤ m → ∀ S, Pass m S ↔ 561105 ≤ S) ↔ 61 ≤ n := by
  constructor
  · intro h
    by_cases small : n ≤ 60
    · have early := (last_return 560909).2.mpr (by decide)
      have := (h 60 (by decide) small 560909).mp early
      omega
    omega
  exact fun h m _ l S => large m S (by omega)

end AtlasFrontier.GapReturn60.LLLLLLRRLRRR
