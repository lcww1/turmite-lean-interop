import Sweep48.Positions
import Sweep48.Edits50364416

namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem startOld : Boundary.lower ((483,223) :: se) true false (decode thin at50352142) = true :=
  by decide +kernel

theorem endOld : Boundary.upper ((483,223) :: se) true false thin at50352142 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Gap48
