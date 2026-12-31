import Switch16.Frontiers

namespace AtlasFrontier.SwitchGuard.Boundary
open TurmiteInterop TurmiteInterop.Itinerary.Corner Sixteenth
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem nw : northwest.verify false true thin at16777216 = true := by decide +kernel

end AtlasFrontier.SwitchGuard.Boundary
