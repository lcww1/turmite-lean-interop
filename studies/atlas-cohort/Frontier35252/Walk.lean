import Frontier726.Opening
import TurmiteInterop.ReplayTile
import TurmiteInterop.MovingReplay

/-! A 256-move opening in a single tile, followed by 768 moves to the first 1024 boundary and 511
full intervals. The checked join preserves every cell and the full pose. -/
namespace AtlasFrontier.Short.Through35252
open TurmiteInterop TurmiteInterop.SparseReplay
open Through726 (Opening)
set_option autoImplicit false

def wide : Replay.Frame := widen grid 8 5 4 5

structure Run where
  row : Record
  start : Snapshot
  last : Snapshot
  tail : Segment wide (ant row.band) start last 524032

structure Extended where
  seed : Opening
  track : Run
  exact_row : seed.row = track.row
  seam : liftTile 8 5 4 seed.last = track.start

theorem Extended.head (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.track.start 256 := by
  rw [← x.seam]
  exact of_tile 8 5 4 5 rfl rfl x.seed.proof

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.track.last 524288 := by
  have h := x.head
  rw [x.exact_row] at h ⊢
  exact h.append x.track.tail

end AtlasFrontier.Short.Through35252
