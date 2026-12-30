import TurmiteInterop.GuardedReplay
import Frontier.Classification
import Opposite.SwitchData

/-! A fixed storage frame, aligned to the corner (543,302).
The lowered edge of the forbidden sector is unbounded. -/
namespace AtlasFrontier.SwitchGuard
open TurmiteInterop TurmiteInterop.SparseReplay GuardedReplay
open LastFailure.Switch
set_option autoImplicit false

abbrev word := ant band
def grid : Replay.Frame := ⟨-561,-545,1136,1216,4⟩
def permit (z : Cell) := decide (z.1 < 543 ∨ 302 < z.2)

/-- Check the computed result by conversion, without traversing a second
copy of the entire board with a decidable equality procedure. -/
theorem checked {ok : Cell → Bool} {a b : Snapshot} {n : Nat}
    (h : loop ok grid word n (MovingReplay.Cursor.start a) = some b) :
    Guarded ok grid word a b n :=
  sound (cursor := MovingReplay.Cursor.start a) h
end AtlasFrontier.SwitchGuard
