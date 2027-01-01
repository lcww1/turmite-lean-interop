import Sweep56.Trace

/-! A finite translation by (−4,0) at lag 24. Both neighbours of
each maximal interval are included in the negative tests. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] walk

def Here (p q : Sample) := q.1 = shift (-4,0) p.1
def Facing (p q : Sample) := Here p q ∧ q.2.1 = p.2.1
def Reading (p q : Sample) := Facing p q ∧ q.2.2 = p.2.2

def Tests (p q : Sample) (i : Nat) :=
  (Here p q ↔ 1 ≤ i ∧ i ≤ 66) ∧
  (Facing p q ↔ 2 ≤ i ∧ i ≤ 66) ∧
  (Reading p q ↔ 2 ≤ i ∧ i ≤ 66 ∧ i ≠ 58 ∧ i ≠ 62 ∧ i ≠ 66)

instance (p q : Sample) (i : Nat) : Decidable (Tests p q i) := by
  unfold Tests Reading Facing Here
  infer_instance

theorem matches24 :
    ((List.range 68).all fun i => decide (Tests (atIndex i) (atIndex (i+24)) i)) = true :=
  by decide +kernel

theorem windows (tr : Exact) (t : Nat) (lo : 58732212 ≤ t) (hi : t ≤ 58732279) :
    let p := pos word blank (t+24) = shift (-4,0) (pos word blank t)
    let d := dir word blank (t+24) = dir word blank t
    let c := old word blank (t+24) = old word blank t
    (p ↔ 58732213 ≤ t ∧ t ≤ 58732278) ∧
    (p ∧ d ↔ 58732214 ≤ t ∧ t ≤ 58732278) ∧
    (p ∧ d ∧ c ↔ 58732214 ≤ t ∧ t ≤ 58732278 ∧
       t ≠ 58732270 ∧ t ≠ 58732274 ∧ t ≠ 58732278) := by
  let i := t - 58732212
  have h : i < 68 := by unfold i; omega
  have m := of_decide_eq_true (List.all_eq_true.mp matches24 i (List.mem_range.mpr h))
  rw [← tr i (by omega),← tr (i+24) (by omega),← Nat.add_assoc,
      show 58732212+i = t by unfold i; omega] at m
  unfold Tests Reading Facing Here sample at m
  simp only [pos,dir,old,and_assoc] at *
  have eq : t = 58732212 + i := by unfold i; omega
  exact ⟨m.1.trans (by omega), m.2.1.trans (by omega),m.2.2.trans (by omega)⟩

end AtlasFrontier.SwitchGuard.Row56
