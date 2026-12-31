import Switch32.Frontiers

namespace AtlasFrontier.SwitchGuard.Survey32
open TurmiteInterop TurmiteInterop.Itinerary.Corner ThirtyTwo
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem sw : southwest.verify false false thin at33554432 = true := by decide +kernel

end AtlasFrontier.SwitchGuard.Survey32
