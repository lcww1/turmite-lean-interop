import Frontier726.Opening
import TurmiteInterop.ReplayTile
import TurmiteInterop.MovingReplay

/-! A 256-move opening and a 768-move interval to the first 1024-move
boundary. The two proof blocks meet at 524288 with a common full state. -/
namespace AtlasFrontier.Short.Through6668
open TurmiteInterop TurmiteInterop.SparseReplay
open Through726 (Opening)
set_option autoImplicit false

def wide : Replay.Frame := widen grid 8 11 8 16

structure Run where
  row : Record
  start : Snapshot
  middle : Snapshot
  last : Snapshot
  early : Segment wide (ant row.band) start middle 524032
  late : Segment wide (ant row.band) middle last 524288

structure Extended where
  seed : Opening
  track : Run
  exact_row : seed.row = track.row
  seam : liftTile 8 11 8 seed.last = track.start

theorem Extended.head (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.track.start 256 := by
  rw [← x.seam]
  exact of_tile 8 11 8 16 rfl rfl x.seed.proof

theorem Extended.half (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.track.middle 524288 := by
  have h := x.head
  rw [x.exact_row] at h ⊢
  exact h.append x.track.early

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.track.last 1048576 := by
  have h := x.half
  rw [x.exact_row] at h ⊢
  exact h.append x.track.late

end AtlasFrontier.Short.Through6668
