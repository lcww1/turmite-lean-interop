import Switch48.Bands

namespace AtlasFrontier.SwitchGuard.Survey48
open TurmiteInterop TurmiteInterop.Itinerary.Corner FortyEight
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem b2 : band southeast true false 24 12 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Survey48
