import Switch56.Bands

namespace AtlasFrontier.SwitchGuard.Survey56
open TurmiteInterop TurmiteInterop.Itinerary.Corner FiftySix
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem b5 : band southeast true false 60 16 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Survey56
