import ShortFrontier.Seed
import TurmiteInterop.ReplayTile
import TurmiteInterop.PatchReplay

/-! Start with the checked dense seed. Each further checkpoint supplies
the pose and only the tiles whose packed values have changed. -/
namespace AtlasFrontier.Short.Through420
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def wide : Replay.Frame := widen grid 1 1 1 1

structure Extended where
  seed : Seed
  parts : List PatchReplay.Patch
  length : parts.length = 3
  checked : PatchReplay.chain wide (ant seed.row.band) (liftTile 1 1 1 seed.last) 256 parts = true

def Extended.last (x : Extended) : Snapshot :=
  PatchReplay.finish (liftTile 1 1 1 x.seed.last) x.parts

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.last 1024 := by
  have tail := PatchReplay.chain_sound x.checked
  rw [x.length] at tail
  exact (of_tile 1 1 1 1 rfl rfl x.seed.proof).append tail

end AtlasFrontier.Short.Through420
