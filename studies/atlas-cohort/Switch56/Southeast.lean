import Switch56.Band0
import Switch56.Band1
import Switch56.Band2
import Switch56.Band3
import Switch56.Band4
import Switch56.Band5

namespace AtlasFrontier.SwitchGuard.Survey56
open TurmiteInterop TurmiteInterop.Itinerary.Corner FiftySix
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem se : southeast.verify true false thin at58720256 = true :=
  bands (by decide +kernel) b0 b1 b2 b3 b4 b5

end AtlasFrontier.SwitchGuard.Survey56
