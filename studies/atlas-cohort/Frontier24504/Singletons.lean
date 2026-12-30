import Frontier24504.Profiles

namespace AtlasFrontier.Short.Through24504
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace Split
open TurmiteLean.Highways.Frontier.LLLLRLLLRRLRLLRR
open Through876 (lineKey lineBlock)

-- The bucket of a key depends only on that key, so every copy of
-- every representative contributes to the same frequency check.
private def bucket (z : Cell) := (z.1.toNat / 3) % 4
private def group (i : Nat) := keys.filter fun z => decide (bucket z = i)
private def checked (i : Nat) :=
  Frequency.covers (group i) 2 (fun z => decide (z ∈ singletons))

private theorem covered0 : checked 0 = true := by decide +kernel
private theorem covered1 : checked 1 = true := by decide +kernel
private theorem covered2 : checked 2 = true := by decide +kernel
private theorem covered3 : checked 3 = true := by decide +kernel

private theorem covered (j : Nat) (h : j < 4) : checked j = true := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact covered0
  · exact covered1
  · exact covered2
  · exact covered3

private theorem witnesses :
    singletons.all (fun z => (selectedLine (-292)).count z == 1) = true :=
  by decide +kernel

/-- The six even residues on x+y = -292 exhaust the singleton classes. -/
theorem singleton_iff (z : Cell) : keys.count z = 1 ↔ z ∈ singletons := by
  constructor
  · intro eq
    have n : (group (bucket z)).count z = keys.count z :=
      List.count_filter (p := fun u => decide (bucket u = bucket z)) (by simp)
    have chk : Frequency.covers (group (bucket z)) 2 (fun u => decide (u ∈ singletons)) = true :=
      covered (bucket z) (Nat.mod_lt _ (by decide))
    exact of_decide_eq_true (Frequency.sound chk (z := z) (by omega) (by omega))
  · intro mem
    have check : singletons.all (fun c => decide (c.1 + c.2 = -292)) = true := by decide
    have n : (selectedLine (-292)).count z = keys.count z :=
      List.count_filter (p := fun (u : Cell) => decide (u.1 + u.2 = -292)) (List.all_eq_true.mp check z mem)
    rw [← n]
    simpa using List.all_eq_true.mp witnesses z mem

theorem hidden (z : Cell) (h : keys.count z = 1) :
    z.1 + z.2 = -292 ∧ lineVisits (z.1 + z.2) = 30 := by
  have check : singletons.all (fun c => decide (c.1 + c.2 = -292)) = true := by decide
  have sum := of_decide_eq_true (List.all_eq_true.mp check z ((singleton_iff z).mp h))
  exact ⟨sum,by rw [sum]; exact two_lines.1⟩
end Split
end AtlasFrontier.Short.Through24504
