import Sweep56.Translation
import Sweep56.Changes

/-! Four equal eight-reading traces. The seventh position removes
a second extreme in the last copy only. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] walk

def offset (k : Nat) : Cell := (-4 * (k : Int),0)
def translate (k : Nat) (p : Sample) : Sample := (shift (offset k) p.1,p.2)
def source (k : Nat) : Cell := shift (offset k) (-312,601)
def remote (k : Nat) : Cell := shift (offset k) (-311,602)

theorem copies : ((List.range 4).all fun k =>
    ((List.range 8).all fun j =>
      decide (atIndex (2+24*k+j) = translate k (atIndex (2+j)))) &&
    decide (4+24*k < 77 ∧ 4+24*k+1 ∈ times ∧
      tip (4+24*k) = remote k ∧ (4+24*k+1 = 77 ↔ k = 3) ∧
      (atIndex (7+24*k)).1 = source k ∧ (atIndex (7+24*k)).2.2 = 3 ∧
      (source k = lowerSite ↔ k = 3) ∧ source k ≠ remote k)) = true :=
  by decide +kernel

theorem same_trace (tr : Exact) (k j : Nat) (hk : k < 4) (hj : j < 8) :
    sample (walk word blank (58732214+24*k+j)) =
      translate k (sample (walk word blank (58732214+j))) := by
  have c := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp copies k (List.mem_range.mpr hk))).1
  have h := of_decide_eq_true (List.all_eq_true.mp c j (List.mem_range.mpr hj))
  rw [show 58732214+24*k+j = 58732212+(2+24*k+j) by omega,
      show 58732214+j = 58732212+(2+j) by omega,tr _ (by omega),tr _ (by omega)]
  exact h

theorem different_losses (s : Start) (tr : Exact) (k : Nat) (hk : k < 4) :
    let t := 58732219 + 24*k
    pos word blank t = source k ∧ old word blank t = 3 ∧
    source k ≠ remote k ∧
    ∀ sx sy z, (Extreme sx sy (Reached word t) z ∧ ¬ Extreme sx sy (Reached word (t+1)) z) ↔
      sx = false ∧ sy = true ∧ (z = remote k ∨ k = 3 ∧ z = source k) := by
  obtain ⟨lt,hit,atTip,last,src,rd,low,diff⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp copies k (List.mem_range.mpr hk))).2
  have read := tr (7+24*k) (by omega)
  rw [show 58732212+(7+24*k) = 58732219+24*k by omega] at read
  refine ⟨?_,?_,diff,?_⟩
  · exact (congrArg Prod.fst read).trans src
  · exact (congrArg (fun p : Sample => p.2.2) read).trans rd
  · intro sx sy z
    have h := (changes s tr (4+24*k) lt sx sy z).1
    rw [atTip,last] at h
    unfold seen at h
    rw [← Nat.add_assoc 58732215 (4+24*k) 1,show 58732215 + (4+24*k) = 58732219 + 24*k by omega] at h
    rw [h]
    grind

end AtlasFrontier.SwitchGuard.Row56
