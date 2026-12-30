import GainOnly.Tape
import TurmiteInterop.MovingReplay
import WrapCases.Gain

/-! A verified terminal segment. Its start is still detached from the blank prefix. -/
namespace AtlasFrontier.GainOnly
open TurmiteInterop TurmiteInterop.SparseReplay LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem layout : screen.finished band = true ∧
    complete screen 4 band start tests = true := by decide +kernel

theorem counts : (screen.targets band).length = 1510 ∧
    (screen.targets band).eraseDups.length = 558 ∧ tests.length = 6 := by decide +kernel

theorem terminal : Segment pad.target (ant band) late atClock 147 :=
  MovingReplay.certify (by decide +kernel)

theorem checks : accepts start tests atClock = true := by decide +kernel

/-- Works with any complete terminal tape, including one reached without
a write bound for the middle of the walk. -/
theorem at_clock {s : Snapshot}
    (endpt : walk (ant band) blank 80669075 = decode pad.target s)
    (ok : accepts start tests s = true) : Arrival 80669075 :=
  masked_entry (r := screen) (bits := 4) (s := s) endpt layout.1 layout.2 ok

/-- The last 147 moves, the terminal pose, and all six masked comparisons
are verified. Only the equality at the earlier clock is required. -/
theorem from_late (endpt : walk (ant band) blank 80668928 = decode pad.target late) :
    Arrival 80669075 := by
  apply at_clock _ checks
  have more (i : Nat) : walk (ant band) blank (80668928+i) =
      walk (ant band) (decode pad.target late) i := by
    induction i with
    | zero => exact endpt
    | succ k ih => exact congrArg (step (ant band)) ih
  exact (more 147).trans terminal.destination

end AtlasFrontier.GainOnly
