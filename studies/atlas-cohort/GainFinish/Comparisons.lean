import GainFinish.Rewind
import GainTwentyFour.Columns

/-! Local matches between the four passes through the stripe. -/
namespace AtlasFrontier.GainFinish
open TurmiteInterop
set_option autoImplicit false
open GainTwentyFour.Columns (w)

/-- The stripe was traversed twice in the same direction. The common
positions have phase difference one, including the two turns that differ. -/
def Parallel (i : Nat) (a b : State) : Prop :=
  (a.cell = b.cell ↔ 1 ≤ i ∧ i < 17) ∧
  (a.cell = b.cell ∧ a.heading = b.heading ↔ 2 ≤ i ∧ i < 17) ∧
  (1 ≤ i → i < 17 → b.read = a.read+1 ∧
    (letter w a.read = letter w b.read ↔ 2 ≤ i ∧ i < 16))

instance (i : Nat) (a b : State) : Decidable (Parallel i a b) := by
  unfold Parallel
  infer_instance

def reflected (a b : State) : Prop :=
  a.cell.1 + b.cell.1 = -336 ∧ a.cell.2 + b.cell.2 = 194

instance (a b : State) : Decidable (reflected a b) := by unfold reflected; infer_instance

/-- Compare around the half-turn centre (-168,97), including a failed
position comparison on either side of the matching interval. -/
def HalfTurn (i : Nat) (a b : State) : Prop :=
  (reflected a b ↔ 1 ≤ i ∧ i < 14) ∧
  (reflected a b ∧ a.heading = GainSeventyTwo.Flux.opposite b.heading ↔ 2 ≤ i ∧ i < 14) ∧
  (1 ≤ i → i < 14 → a.read ≠ b.read ∧ (letter w a.read = letter w b.read ↔ 2 ≤ i ∧ i < 13))

instance (i : Nat) (a b : State) : Decidable (HalfTurn i a b) := by
  unfold HalfTurn
  infer_instance

end AtlasFrontier.GainFinish
