import Sweep48.Positions
import Sweep48.Edits52330496

/-! Only the last 48 moves require a step-by-step check. The check reads
the heads of the actual walk from one saved board. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

private theorem changes :
    ((List.range 48).all fun i =>
      decide (Boundary.insert true false (east (52330091+i))
        (pos word (decode thin at52330091) (i+1)) = east (52330091+i+1))) = true :=
  by decide +kernel

attribute [local irreducible] walk

theorem trail (start : walk word blank 52330091 = decode thin at52330091)
    (base : Boundary true false (Reached word 52330091) low) (i : Nat) (hi : i ≤ 48) :
    Boundary true false (Reached word (52330091+i)) (east (52330091+i)) := by
  induction i with
  | zero => exact base
  | succ i ih =>
    have p := (ih (by omega)).step
    have h := of_decide_eq_true (List.all_eq_true.mp changes i (List.mem_range.mpr (by omega)))
    have head : pos word blank (52330091+i+1) = pos word (decode thin at52330091) (i+1) := by
      unfold pos
      rw [Nat.add_assoc,← join,start]
    rw [head,h] at p
    exact p

end AtlasFrontier.SwitchGuard.Gap48
