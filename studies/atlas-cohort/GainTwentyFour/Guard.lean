import GainTwentyFour.Approach
import TurmiteInterop.GuardedReplay

/-! A continuation checker for the thirty-one phases and six turns.
The continuation may use a larger frame than the verified prefix. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay LastFailure.LLRRLLR
open Columns
set_option autoImplicit false
set_option maxRecDepth 65536

/-- The endpoint is tested only at the pose and thirty-seven cells. -/
def accepts (f : Replay.Frame) (s : Snapshot) : Bool :=
  decide (Probe.pose (decode f s) = top) &&
    (sample.all fun z => decide (read f s.board z = digit z)) &&
    (stripe.all fun z => decide (right (read f s.board z)))

theorem tested (f : Replay.Frame) (s : Snapshot) :
    accepts f s = true ↔ Probe.pose (decode f s) = top ∧
      Digits (decode f s) ∧ Right (decode f s) := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]
  rfl

def Clear (s : State) := ∀ z, allow z = false → s.symbols z = 0
def Permitted (s : State) (n : Nat) := ∀ i, i < n → allow (pos w s i) = true

theorem untouched {s : State} {n : Nat} (start : Clear s) (ok : Permitted s n) :
    Clear (walk w s n) := fun z off => (GuardedReplay.untouched ok off).trans (start z off)

theorem continued_iff {t : Nat} {s : State}
    (endAt : GainSixteen.Ray.state t = s) (clear : Clear s) (head : Probe.pose s = top) :
    Arrival (t+62) ↔ Digits s ∧ Right s := by
  subst s
  exact arrival_iff ⟨head,clear⟩

theorem continued_clocks {t : Nat} {s : State}
    (endAt : GainSixteen.Ray.state t = s) (clear : Clear s) (head : Probe.pose s = top)
    (hit : Arrival (t+62)) : Short62.Proved (GainSixteen.claimAt (t+10)) := by
  subst s
  exact four_clocks ⟨head,clear⟩ hit

theorem check_iff {t : Nat} {f : Replay.Frame} {s : Snapshot}
    (endAt : GainSixteen.Ray.state t = decode f s) (clear : Clear (GainSixteen.Ray.state t)) :
    accepts f s = true ↔ Probe.pose (GainSixteen.Ray.state t) = top ∧ Arrival (t+62) := by
  rw [tested,← endAt]
  exact and_congr_right (fun h => (arrival_iff ⟨h,clear⟩).symm)

theorem check_clocks {t : Nat} {f : Replay.Frame} {s : Snapshot}
    (endAt : GainSixteen.Ray.state t = decode f s) (clear : Clear (GainSixteen.Ray.state t))
    (checked : accepts f s = true) :
    Arrival (t+62) ∧ Short62.Proved (GainSixteen.claimAt (t+10)) := by
  obtain ⟨head,hit⟩ := (check_iff endAt clear).mp checked
  exact ⟨hit, four_clocks ⟨head,clear⟩ hit⟩

end AtlasFrontier.GainTwentyFour
