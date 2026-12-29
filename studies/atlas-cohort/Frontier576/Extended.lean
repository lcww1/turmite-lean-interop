import ShortFrontier.Seed
import TurmiteInterop.ReplayTile
import TurmiteInterop.CheckpointReplay

/-! Seven additional intervals. The last endpoint is a full checkpoint
and every patch has a full starting state. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.CheckpointReplay
set_option autoImplicit false

def wide : Replay.Frame := widen grid 1 1 1 1

structure Extended where
  seed : Seed
  parts : List Checkpoint
  length : parts.length = 7
  checked : CheckpointReplay.chain wide (ant seed.row.band) (liftTile 1 1 1 seed.last) 256 parts = true

def Extended.start (x : Extended) := liftTile 1 1 1 x.seed.last
def Extended.last (x : Extended) := finish x.start x.parts

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.last 2048 := by
  have h := CheckpointReplay.resume (of_tile 1 1 1 1 rfl rfl x.seed.proof) x.checked
  rw [x.length] at h
  exact h

end AtlasFrontier.Short.Through576
