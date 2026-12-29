import ShortFrontier.Seed
import TurmiteInterop.ReplayTile
import TurmiteInterop.MovingReplay

/-! Reuse the exact first 256 moves, then check 256 more with an active tile. -/
namespace AtlasFrontier.Short.Through320
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def wide : Replay.Frame := widen grid 1 1 1 1

structure Extended where
  seed : Seed
  last : Snapshot
  checked : MovingReplay.check wide (ant seed.row.band) (liftTile 1 1 1 seed.last) 256 last = true

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.last 512 :=
  (of_tile 1 1 1 1 rfl rfl x.seed.proof).append (MovingReplay.certify x.checked)

end AtlasFrontier.Short.Through320
