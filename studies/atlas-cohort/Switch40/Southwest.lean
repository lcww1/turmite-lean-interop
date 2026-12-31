import Switch40.Frontiers

namespace AtlasFrontier.SwitchGuard.Survey40
open TurmiteInterop TurmiteInterop.Itinerary.Corner Forty
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem sw : southwest.verify false false thin at41943040 = true := by decide +kernel

end AtlasFrontier.SwitchGuard.Survey40
