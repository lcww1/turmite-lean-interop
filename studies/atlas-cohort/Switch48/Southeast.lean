import Switch48.Band0
import Switch48.Band1
import Switch48.Band2
import Switch48.Band3
import Switch48.Band4
import Switch48.Band5

namespace AtlasFrontier.SwitchGuard.Survey48
open TurmiteInterop TurmiteInterop.Itinerary.Corner FortyEight
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem se : southeast.verify true false thin at50331648 = true :=
  bands (by decide +kernel) b0 b1 b2 b3 b4 b5

end AtlasFrontier.SwitchGuard.Survey48
