import Sweep48.Positions
import Sweep48.Edits51675136
import Sweep48.Edits52330496

namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem startNew : Boundary.lower ((-290,581) :: nw) false true (decode thin at51667423) = true :=
  by decide +kernel

theorem endNew : Boundary.upper ((-290,581) :: nw) false true thin at52330139 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Gap48
