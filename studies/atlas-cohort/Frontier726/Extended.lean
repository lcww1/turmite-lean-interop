import Frontier726.Opening
import Frontier726.Trail

/-! Join a possibly transferred opening to a proof with translated leaves.
Equality at the seam includes the entire board and pose. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

structure Extended where
  seed : Opening
  track : Track
  exact_row : seed.row = track.row
  seam : liftTile 2 2 1 seed.last = track.start

def Extended.last (x : Extended) := x.track.last

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.last 4096 := by
  have head := of_tile 2 2 1 1 rfl rfl x.seed.proof
  rw [x.seam,x.exact_row] at head
  rw [x.exact_row]
  exact head.append x.track.checked.sound

end AtlasFrontier.Short.Through726
