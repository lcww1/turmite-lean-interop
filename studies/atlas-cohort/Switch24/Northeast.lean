import Switch24.Frontiers

namespace AtlasFrontier.SwitchGuard.Survey24
open TurmiteInterop TurmiteInterop.Itinerary.Corner TwentyFour
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem ne : northeast.verify true true thin at25165824 = true := by decide +kernel

end AtlasFrontier.SwitchGuard.Survey24
