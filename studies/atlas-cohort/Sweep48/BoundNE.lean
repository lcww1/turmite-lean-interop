import Sweep48.Positions
import Sweep48.Edits50364416
import Sweep48.Edits52330496

namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem startNE : Boundary.lower ne true true (decode thin at50352142) = true :=
  by decide +kernel

theorem endNE : Boundary.upper ne true true thin at52330139 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Gap48
