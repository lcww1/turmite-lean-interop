import Return92.Mask
import TurmiteInterop.MovingReplay

/-! Verify the terminal fragment on the proposed earlier state. Reaching
that state from blank remains a separate open replay problem. -/
namespace AtlasFrontier.LastFailure.Return92
open TurmiteLean.Highways.Frontier
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem terminal : Segment frame (ant band) late endpoint 1387 :=
  MovingReplay.certify (by decide +kernel)

theorem passed : GainOnly.accepts start tests endpoint = true := by decide +kernel

def ReachedCut := walk (ant band) blank 32940032 = decode frame late

theorem from_cut (eq : ReachedCut) : Arrival 32941419 ∧ Extra := by
  apply masked _ passed
  have more (i : Nat) : walk (ant band) blank (32940032+i) =
      walk (ant band) (decode frame late) i := by
    induction i with
    | zero => exact eq
    | succ k ih => exact congrArg (step (ant band)) ih
  exact (more 1387).trans terminal.destination

theorem from_cut_return92 (eq : ReachedCut) :
    (∃ S, Gap (Pass 90) 32941419 S) ∧
    (∀ m, 91 ≤ m → m ≤ 182 → ¬ ∃ S, Gap (Pass m) 32941419 S) ∧
    (∃ S, Gap (Pass 183) 32941419 S) :=
  return92 (from_cut eq).1 (from_cut eq).2

end AtlasFrontier.LastFailure.Return92
