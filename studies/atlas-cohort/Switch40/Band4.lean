import Switch40.Bands

namespace AtlasFrontier.SwitchGuard.Survey40
open TurmiteInterop TurmiteInterop.Itinerary.Corner Forty
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem b4 : band southeast true false 48 12 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Survey40
