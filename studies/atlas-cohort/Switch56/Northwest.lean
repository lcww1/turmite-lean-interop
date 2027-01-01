import Switch56.Bands

namespace AtlasFrontier.SwitchGuard.Survey56
open TurmiteInterop TurmiteInterop.Itinerary.Corner FiftySix
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

private theorem nw0 : band northwest false true 0 12 = true := by decide +kernel
private theorem nw1 : band northwest false true 12 12 = true := by decide +kernel
private theorem nw2 : band northwest false true 24 12 = true := by decide +kernel
private theorem nw3 : band northwest false true 36 12 = true := by decide +kernel
private theorem nw4 : band northwest false true 48 12 = true := by decide +kernel
private theorem nw5 : band northwest false true 60 16 = true := by decide +kernel

theorem nw : northwest.verify false true thin at58720256 = true :=
  bands (by decide +kernel) nw0 nw1 nw2 nw3 nw4 nw5

end AtlasFrontier.SwitchGuard.Survey56
