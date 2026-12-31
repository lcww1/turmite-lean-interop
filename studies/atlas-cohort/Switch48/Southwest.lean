import Switch48.Frontiers

namespace AtlasFrontier.SwitchGuard.Survey48
open TurmiteInterop TurmiteInterop.Itinerary.Corner FortyEight
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem sw : southwest.verify false false thin at50331648 = true := by decide +kernel

end AtlasFrontier.SwitchGuard.Survey48
